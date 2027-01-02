"""The fifteen rational inequalities in 107zk."""
from fractions import Fraction as Q
from math import ceil, factorial


def upper(k):
    u = Q(k,16)
    a = Q(157,50)/(1+u)
    x = a*u
    c = 1 - x**2/2 + x**4/24
    y = a*(x-x**3/6)/c
    assert c > 0 and y > 0
    e = sum(y**i/factorial(i) for i in range(8))
    return ceil(10000*2*c/(c+e))


entries = [upper(k) for k in range(1,16)]
print(entries)
assert entries == [7228,5081,3481,2318,1491,919,535,289,141,61,22,6,1,1,1]
v = Q(5000 + sum(entries), 160000)
print(v)
assert v < Q(1,6)
