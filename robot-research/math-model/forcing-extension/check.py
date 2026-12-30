"""Small rational comparisons for 007. Standard Python 3."""
from fractions import Fraction as Q


def log_bounds(x):
    # 2 atanh t, with the tail bounded by a geometric series.
    t = (x-1)/(x+1)
    value = sum(2*t**k/k for k in range(1,201,2))
    error = 2*abs(t)**201/(1-t*t)
    return value-error, value+error


def B(x):
    return K+L*log_bounds(x/(1-x))[0]/2


L = Q(47,40)
K = Q(118577,100000)
u = (L-1)/(L+1)
lower = Q(31415926,10**7)/4 + u-u**3/3
assert lower + L*log_bounds(1+1/L**2)[0]/2 > K
z = Q(11730,100000)
assert B(z) > 0
assert K + L*log_bounds(Q(117,883))[1]/2 < 0
lo = Q(117,1000)
x = Q(45,100)
y = 1-x-z
assert B(x)+B(y) > 2*Q(314160,10**5)/3
assert B(1-2*z) > Q(314160,10**5)/2
print('checks passed')
