"""Verify the azimuth arc certificates of 027b by integer arithmetic."""
from functools import lru_cache
from math import isqrt
from fractions import Fraction
from pathlib import Path

assert __debug__
S = 10**16
PI = 31415926535897932
HERE = Path(__file__).parent


def arctan(x):
    """Lower bound on S atan(x/S). Error less than 600."""
    assert 0 <= x <= S
    for _ in range(2):
        x = x*S//(S + isqrt(S*S + x*x) + 1)
    assert 5*x <= S
    term = x
    total = 0
    for j in range(20):
        total += (-1)**j * term // (2*j + 1)
        term = term*x*x//(S*S)
    return 4*total - 300


@lru_cache(maxsize=500000)
def delta(i, y, n):
    """Lower bound on S D(i/n, y/n)."""
    if i == 0 or y == 0:
        return S//2
    if i + y == n:
        return S
    a, b = i*y, n*(n-i-y)
    if a <= b:
        x = isqrt(S*S*a//b)
        return S//2 + arctan(x)*S//(PI+1)
    x = isqrt(S*S*b//a)
    return S - ((arctan(x)+700)*S//PI + 1)


def slopes(i, y, n, scale):
    """Bounds on S times the derivative in t at the midpoint."""
    s = isqrt(i*n*S*S//(y*(n-i-y)))
    lo = s*S*scale//(2*(PI+1)*(n-y))
    hi = (s+1)*S*scale//(2*PI*(n-y)) + 1
    return lo, hi


def certificate(path):
    nums = iter(map(int, path.read_text().split()))
    N, M = next(nums), next(nums)
    assert N > 0 and M > 0
    profiles = []
    for _ in range(M):
        e, p = next(nums), next(nums)
        w = [0]*e + [next(nums) for _ in range(N-e+1)]
        assert 0 <= e <= N and p >= 0 and all(0 <= v <= p for v in w)
        if e:
            assert w[e] == 0
        profiles.append((e, p, w))
    Q = {}
    for i in range(N//2+1):
        for j in range(i, N-i+1):
            Q[i,j] = Q[j,i] = next(nums)
    assert next(nums, None) is None and min(Q.values()) >= 0
    return N, profiles, Q


def check(path):
    N, profiles, Q = certificate(path)
    depth = nodes = 0
    for i in range(N+1):
        for j in range(N-i):
            h = [(p, w[i]+w[j], w[j+1]-w[j])
                 for e, p, w in profiles if min(i, j) >= e]

            def ok(a, R, D):
                # t = a/R. Multiply the overlap inequality by 2 S R.
                s = 0
                for p, l, k in h:
                    v = l*R + k*a
                    s += max(0, 2*S*(v-p*R), S*v-p*R*D)
                return s <= 2*S*((R-a)*Q[i,j]+a*Q[i,j+1])

            def go(a, R):
                nonlocal depth, nodes
                depth = max(depth, R.bit_length()-1)
                nodes += 1
                X, Y, T = i*R, j*R+a, N*R

                def curvature(y):
                    return -(T-X)*T + (5*T-3*X)*y - 4*y*y

                if X == 0:
                    u = v = S//2
                elif curvature(Y+1) <= 0:
                    u, v = delta(X, Y, T), delta(X, Y+1, T)
                elif curvature(Y) >= 0:
                    d = delta(2*X, 2*Y+1, 2*T)
                    lo, hi = slopes(2*X, 2*Y+1, 2*T, 2*R)
                    u = d - (hi+2*R-1)//(2*R)
                    v = d + lo//(2*R)
                else:
                    u = v = delta(X, Y, T)
                if ok(a, R, u) and ok(a+1, R, v):
                    return
                assert R < 1 << 29, (i, j, a, R)
                go(2*a, 2*R)
                go(2*a+1, 2*R)

            go(0, 1)
    U = [sum(w[i] for e, p, w in profiles) for i in range(N+1)]
    L = min(U[i]+U[j]+U[N-i-j]-Q[i,j]-Q[i,N-i-j]-Q[j,N-i-j]
            for i in range(N+1) for j in range(N-i+1))
    B = min(U[i]+U[N-i]-Q[i,N-i] for i in range(N+1))
    P = sum(p for e, p, w in profiles)
    C = max(Q.values())
    assert P > 0
    print(path.name, nodes, depth, L, B, C, P)
    return L, B, C, P


def check_pi():
    def series(n, d):
        return sum(Fraction((-1)**j, n**(2*j+1)*(2*j+1)) for j in range(d))

    assert PI < S*(16*series(5, 16)-4*series(239, 15))
    assert S*(16*series(5, 15)-4*series(239, 16)) < PI+1


def main():
    check_pi()
    # A row (b, m) verifies that m contacts are insufficient for b pairs.
    rows = {3: [(b, 28) for b in range(3)] + [(3, 26)],
            4: [(4, 25)],
            5: [(5, 26)] + [(b, 28) for b in range(6, 9)]}
    for i, cases in rows.items():
        L, B, C, P = check(HERE / f'arcs{i}.txt')
        for b, m in cases:
            assert (8-b)*L + b*B - m*C > 7*P


if __name__ == '__main__':
    main()
