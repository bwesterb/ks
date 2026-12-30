"""Bounds in 038. Uses only Python's standard library."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from enclosures import I, S, asin, c, interval, pi, sqrt


def atan(s):
    return asin(s / sqrt(1+s**2))


def root(k):
    # atan(s/t) + k atan(s) increases strictly in s.
    lo, hi = 0, S//2
    for _ in range(56):
        mid = (lo+hi)//2
        s = I(mid, mid)
        t = c*sqrt(1-s**2)
        value = atan(s/t)+k*atan(s)-pi/4
        if value.hi < 0:
            lo = mid
        else:
            assert value.lo > 0
            hi = mid
    assert 0 < lo < hi < S//2
    return I(lo, hi)


def third(k):
    if k == 0:
        return interval(0)
    s = root(k)
    return (interval(k)/4-interval(1)/6
            - ((k*k-1)*atan(s)+k*c*asin(s))/pi)


def check():
    g = 3*c-2
    F = [3*third(k) for k in range(12)]
    exact = interval(1)/4-3*c*asin(interval(1)/3)/pi
    exact.check('f(1,1,1)', 205294641, 205294642, 10**10)
    assert (F[1]-exact).lo <= 0 <= (F[1]-exact).hi
    for k, f in enumerate(F[1:], 1):
        print(k, f.lo/S, f.hi/S)
    for t, n in [(9, 45), (10, 39), (11, 33), (12, 27), (13, 21),
                 (14, 15), (15, 9), (16, 3)]:
        required = 2-t*g
        assert ((n-1)*exact).hi < required.lo < required.hi < (n*exact).lo
        print(t, 'bases need', n, 'islands')
        if t in (10, 11):
            assert ((n-2)*exact+F[2]).hi < required.lo
    assert (22*F[10]).hi < (2-11*g).lo
    assert (36*F[1]+33*(F[2]-F[1])).hi < (2-9*g).lo
    # In a nine-base system all bases would have to be disjoint.
    # Eight outside contacts per base, split 3+3+2.
    assert (9*(8*F[1]+4*F[2])/3).hi < (2-9*g).lo
    print('All checks passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
