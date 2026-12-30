"""Directed rational checks for selected quantitative frame bounds."""
from fractions import Fraction as Q
from math import asin, sqrt, pi


def tangent(q):
    """f(x) = asin sqrt(x) <= A*x + B, x in [0,1/2], for q >= 1."""
    assert q >= 1
    t = 1/q
    a = (q+t)/2
    b = sum((-1)**i*t**(2*i+1)/(2*i+1) for i in range(13)) - t/2
    return a,b


def lower(T,U,m):
    # Floating point chooses a rational slope. Only fractions prove the bound.
    def choose(n):
        q = Q(round(1000*sqrt(float(n/m-1))),1000)
        return tangent(q)
    a,b = choose(U)
    c,d = choose(T)
    pi_lo = Q(3141592653589793,10**15)
    return (pi_lo/2-U*b-T*d)/(a+c)


def report(T,U):
    lo,hi = 0,.49
    for _ in range(55):
        m = (lo+hi)/2
        if U*asin(sqrt(m/U))+T*asin(sqrt(m/T)) < pi/2:
            lo = m
        else:
            hi = m
    M = lower(T,U,Q(lo))
    assert 0 < M < Q(1,2)
    return int(10**6*M)

for T in (7,8,9,10,11,12):
    values = [report(T,U) for U in range(1, min(T,6)+1)]
    print(T, *values)
    for U,x in enumerate(values,1):
        assert lower(T,U,Q(x,10**6)) > Q(x,10**6)
