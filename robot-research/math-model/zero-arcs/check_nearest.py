"""Exact nearest-direction charge in 101zn. Entries are in table units."""
from fractions import Fraction
from check_flanks import HERE, Zero, certificate, check, check_pi


def verify():
    check_pi()
    table = Zero(HERE / 'activated.txt')
    n, rows, _ = certificate(table)
    for e, p, w in rows:
        assert 0 <= 2*e < n and p > 0
        assert all(x <= y for x, y in zip(w, w[1:]))
        assert w[e+1] > 0 and (e or w[0] > 0)
        assert 4*w[n//2] >= p
    L, B, overlap, P = check(table)
    C = P-B-sum(max(0, p-2*w[-1]) for e, p, w in rows)
    assert n % 2 == 0 and overlap == 0 and 4*(6*L-5*P) > 10*C > 0
    best = 0
    for i in range(n//2):
        knots = {Fraction(0), Fraction(1)}
        for e, p, w in rows:
            if e > i:
                continue
            for j in (i, n-i-1):
                if w[j] == w[j+1]:
                    continue
                for z in (1, 3):
                    t = Fraction(z*p-4*w[j], 4*(w[j+1]-w[j]))
                    if 0 < t < 1:
                        knots.add(t if j == i else 1-t)
        for t in knots:
            value = 0
            for e, p, w in rows:
                if e > i:
                    continue
                a = w[i]+t*(w[i+1]-w[i])
                b = w[n-i]+t*(w[n-i-1]-w[n-i])
                q = Fraction(p, 4)
                value += max(0, min(q, p-b)-a)+max(0, min(q, p-a)-b)
            best = max(best, value)
    print("nearest", best, "half the general bound", C//2)
    assert 2*best < C


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
