"""Rational check of the higher-multiplicity charge in 048."""

from fractions import Fraction as Q
from math import factorial

A = 155524
C = 39710


def atan(x, terms):
    return sum((-1)**i * x**(2*i+1) / (2*i+1) for i in range(terms))


def sine(x, terms):
    return sum((-1)**i * x**(2*i+1) / factorial(2*i+1) for i in range(terms))


# Machin's identity with alternating series bounds.
a, b = Q(1, 5), Q(1, 239)
lo = Q('3.14159265358979')
hi = Q('3.14159265358980')
assert lo < 16*atan(a, 12) - 4*atan(b, 13)
assert hi > 16*atan(a, 13) - 4*atan(b, 12)


def below(r, k, allowance):
    # G(2r/(2r+k)) <= limit is equivalent to the sine comparison.
    u = Q(2*r, 2*r+k)
    limit = (Q(2*allowance, 10**7) + Q(4*r, 3)) / (2*r+k)
    assert 0 < u <= 1 and 0 < limit < 1
    left = sine(hi*u/4, 9)
    right = sine(lo*limit/4, 10)
    return left**2 < 2*right**2


for r in range(3, 8):
    for k in range(15):
        allowance = A*k + C*(3*r-min(k, 2*r))
        assert below(r, k, allowance), (r, k)
    print('r =', r, 'verified at 0 <= k <= 14')
