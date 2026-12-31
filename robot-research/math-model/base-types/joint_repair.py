"""Simultaneous contact cost of two repaired pair contexts at table four."""
from slot_arcs import ARC, certificate, check, check_pi, drop
from check import S, PI, arctan, delta
from math import isqrt


def upper(i, j, n):
    """Upper bound on S D(i/n, j/n) with the same rounding as 027b."""
    if i+j >= n:
        return S
    a, b = i*j, n*(n-i-j)
    if a <= b:
        x = isqrt(S*S*a//b)
        return S//2 + ((arctan(x)+700)*S+PI-1)//PI
    x = isqrt(S*S*b//a)
    return S-arctan(x)*S//(PI+1)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_pi()
    file = ARC/'arcs4.txt'
    L, B, C, P = check(file)
    n, rows, _ = certificate(file)
    assert n == 48
    for e, p, w in rows:
        assert 2*e < n and p > 0
        u = w[e:n-e+1]
        omega = drop(u)
        j = n*max(0, max(a-b for a, b in zip(u, u[1:])))
        assert 100*omega <= 9*p and 100*j*omega <= 36*p*p
        if e:
            assert drop([a-b for a, b in zip(u, reversed(u))]) == 0
    assert [i for i, row in enumerate(rows) if row[0] == 0] == [0]
    _, _, w0 = rows[0]
    g = [a-b for a, b in zip(w0, reversed(w0))]

    def limits(w, t, r):
        # Linear on [t/r,(t+1)/r]. Return r times its extrema.
        i, a = divmod(t, r)
        u = r*w[i] + a*(w[i+1]-w[i])
        v = u + w[i+1]-w[i]
        return min(u, v), max(u, v)

    nodes = hard = depth = 0

    def visit(y, z, r):
        nonlocal nodes, hard, depth
        nodes += 1
        depth = max(depth, r.bit_length()-1)
        if y > z or limits(g, y, r)[1] <= limits(g, z, r)[0]:
            return
        hard += 1
        t = r*n
        lo = delta(y, t-z-1, t)
        hi = upper(y+1, t-z, t)
        # Each contribution is scaled by 2*r*S.
        total = 0
        for e, p, w in rows:
            if y < r*e:
                continue
            def span(i):
                a, b = limits(w, i, r)
                return S*a, S*b
            a, A = span(t-z-1)
            b, B1 = span(z)
            c, C1 = span(y)
            d, D1 = span(t-y-1)
            u = r*p*S
            l, h = lo*r*p, hi*r*p
            # Bound a clash with an original selection by the contact
            # bound and both marginal probabilities after the repairs.
            orig = max(0, 2*(A+C1-u), A+C1-l)
            price = min(orig, max(2*A, u+A-b), max(2*C1, u+C1-d))
            free = max(0, min(u-b, 2*u-l-c)-max(a, u-h+d))
            blocked = max(0, min(u-B1, l-C1)-max(A, h+D1-u))
            # Keep the signed saving across rows.
            corr = free-blocked
            if e:
                corr = min(0, corr)
            joint = price+corr
            if e and y == r*e:
                joint = max(0, joint)
            total += joint
        if total <= 2*C*r*S:
            return
        assert r < 2**25, (y/r, z/r, total/(2*r*S))
        for i in (0, 1):
            for j in (0, 1):
                visit(2*y+i, 2*z+j, 2*r)

    for y in range(n//2):
        for z in range(y, n-y):
            if y != z or g[y] > g[y+1]:
                visit(y, z, 1)
    print('boxes', nodes, 'tested', hard, 'depth', depth)
    margin = 4*L+4*B-7*P-25*C
    print('margin', margin)
    assert margin > 0


if __name__ == '__main__':
    main()
