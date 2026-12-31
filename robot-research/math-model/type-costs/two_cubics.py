"""Directed angular and counting checks for 057o."""
from math import isqrt

from four_blockers import J, UNIT, angles, families, worst

N = 8192                 # angle units per quarter turn
K = 1000                 # units for coefficients and polar heights
S = 10**9                # square roots rounded at this scale


def tails(high, low):
    """Height above 0.72 or 0.75 with one specified horizontal winner."""
    W, H = 4000, 1024
    offsets = [low(H, H+h) + low(H, 2*H-h-1) for h in range(H//2)]
    values = []
    for j in range(720*W//K, W):
        ht = W*W-j*j
        if 3*ht < W*W:
            break
        w2 = 2*high(W*W, 3*ht)
        w3 = 0
        for h, a in enumerate(offsets):
            z1, z2 = j*j*(H-h-1), ht*(H+h+1)
            z3, z4 = j*j*h, ht*(2*H-h)
            if z1 <= z2 and z3 <= z4:
                w3 = max(w3, high(z1, z2)+high(z3, z4)-a)
        values.append(min(w2, w3))
    return {t: J.ceil(sum(values[(t-720)*W//K:])*UNIT, 2*N*W)
            for t in (720, 750)}


def miss(c, h, t, high, low):
    """Upper bound for a private winner's missing area above t/K."""
    H = 128

    def side(n):
        # The squared height of the unit side normal is at least p/q.
        p, q = n*n, 2*S*S*K*K
        left = high(K*K*p, (K*K-t*t)*q)
        right = low(t*t*p, (K*K-t*t)*(q-p))
        return K*left-t*right

    b = isqrt((K*K-(c+h)**2)*S*S)

    def pair(z):
        turns = isqrt(S*S*(z+1)//H)+1
        back = isqrt(S*S*z//H)
        return side(b-(c+h)*turns)+side(b+c*back)

    total = max(pair(z)+pair(H-z-1) for z in range(H//2))
    return J.ceil(total*UNIT, 2*N*K)


def moments(tail, high, low):
    """Both coefficients at most 0.24."""
    # The half-angle sine exceeds 0.0174 by the eight-base cap bound.
    assert 4*3199*174**2 < 19700**2
    step = 5
    grid = range(0, 240, step)
    deficits = {(c, t): miss(c, step, t, high, low)
                for c in grid for t in tail}
    best = []
    for c in grid:
        for d in range(c, 240, step):
            half = max(17400, isqrt((c*c+d*d)*10**6//4))
            loss = 410*half//100
            value, t = min((t*UNIT//K - 2*UNIT//3 - loss
                            + deficits[c, t] + deficits[d, t] + 4*tail[t], t)
                           for t in tail)
            best.append((value, t, c, d))
    print("Cubic moment", len(best), max(best))
    return max(best)[0]


def polar(tail, high, low):
    """Larger coefficient at least 0.24. Polar axis is the first winner."""
    step = 10
    threshold = 750
    heights = range(isqrt(K*K//3), K)
    widths = {j: max(0, N-2*low((j+1)**2, K*K-(j+1)**2)) for j in heights}
    a = isqrt(S*S//3)

    def north(c, j):
        # Lower bound for the excluded half-angle around the third axis.
        n = threshold*S*K-isqrt((K*K-c*c)*S*S)*j
        z = c*c*S*S*(K*K-j*j)
        return low(n*n, z) if n >= 0 else 2*N-high(n*n, z)

    def second(r, j):
        # Upper bound for the second winner's half-angle.
        n = a*K-r*(j+1)
        k = j+(n <= 0)
        z = (S*S-r*r)*(K*K-k*k)
        if n == 0 and z == 0:
            return 2*N
        return high(n*n, z) if n >= 0 else 2*N-low(n*n, z)

    def shift(c, d, rounding):
        x = c*c*(K*K-d*d)
        return rounding(x, x+d*d*K*K)

    def cover(length, width):
        turns, rest = divmod(length, N)
        return turns*width+min(rest, width)

    def small_cap(c, d):
        # Upper bound for the sum of the two squared half-angle tangents.
        u = (S*K+isqrt(S*S*(K*K-c*c)))**2
        v = (S*K+isqrt(S*S*(K*K-d*d)))**2
        return 32*S*S*(c*c*v+d*d*u) <= u*v

    peaks = [[], []]
    for c in range(0, 820, step):
        az = [min(north(c, j), north(c+step, j))
              for j in range(heights.start, K+1)]
        north_lo = [min(u, v) for u, v in zip(az, az[1:])]
        for d in range(max(240, c), 950, step):
            g = (K*K-c*c)*(K*K-d*d)
            if 9*g <= K**4:
                break
            r = isqrt(S*S*g//K**4)+1
            left = shift(c+step, d, low)
            right = shift(c, d+step, high)
            single = double = 0
            for j, b in zip(heights, north_lo):
                a2 = second(r, j)
                u = max(0, min(4*N-b, right+a2)-max(b, left-a2))
                v = max(0, -b-max(b-4*N, left-a2))

                def allowed(w):
                    return min(cover(u, w)+cover(v, w),
                               cover(2*a2, w), cover(4*N-2*b, w))

                single += allowed(widths[j])
                double += allowed(min(N, 2*widths[j]))

            for e, value in enumerate((single, double)):
                if e and small_cap(c+step, d+step):
                    continue
                total = J.ceil(value*UNIT, 4*N*K)+4*tail[threshold]
                peaks[e].append((total, c, d))
    print("Polar", [len(p) for p in peaks], [max(p) for p in peaks])
    return tuple(max(p)[0] for p in peaks)


def counts():
    # Invoke 057m with zero joint upper bounds to read off its lower bounds.
    # An isolated edge is necessary for a centre target.
    zeros = {(e, z): 0 for e in range(3) for z in range(3)}
    for w in range(3, 8):
        rows = [worst(x, zeros) for x in families(30-w, 10, 2, 5)]
        all_rows = min(v[0] for v, _ in rows)
        isolated = min((v[0] for v, types in rows if 0 in types), default=UNIT)
        print("Centres", w, len(rows), all_rows, isolated)
        assert len(rows) == (4, 7, 14, 26, 45)[w-3]
        assert all_rows >= 931700 and isolated >= 992670


def run():
    high, low = angles(N)
    tail = tails(high, low)
    print("Horizontal tails", tail)
    assert tail == {720: 111003, 750: 57547}
    assert moments(tail, high, low) == 915631
    assert polar(tail, high, low) == (903948, 956718)
    counts()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    run()
