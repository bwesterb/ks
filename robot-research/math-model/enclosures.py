"""Directed fixed-point enclosures for 001 and 002. Standard Python 3, no dependencies."""
from math import isqrt, factorial

S = 10**30

def interval(a):
    if isinstance(a, I):
        return a
    assert type(a) is int
    return I(a*S, a*S)

class I:
    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        b = interval(other)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, other):
        b = interval(other)
        p = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return I(min(p)//S, -(-max(p)//S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = interval(other)
        assert b.lo > 0
        return self * I(S*S//b.hi, -(-S*S//b.lo))

    def __rtruediv__(self, b):
        return interval(b)/self

    def __pow__(self, n):
        assert type(n) is int and n >= 0
        out = interval(1)
        for _ in range(n):
            out = out*self
        return out

    def check(self, name, lo, hi, scale=10**9):
        # Floats only for reporting.
        print(name, self.lo/S, self.hi/S)
        if not lo*S < self.lo*scale <= self.hi*scale < hi*S:
            raise ValueError(name)
        return self

def sqrt(x):
    x = interval(x)
    return I(isqrt(x.lo*S), isqrt(x.hi*S)+1)

def trig(x, start):
    # Taylor through degree 31, |remainder| <= 2^32 / 32!
    assert -2*S <= x.lo and x.hi <= 2*S
    return sum((-1)**i * x**k / factorial(k)
               for i, k in enumerate(range(start, 32, 2))) + I(-S,S)*2**32/factorial(32)

def sin(x):
    return trig(x, 1)

def cos(x):
    return trig(x, 0)

def asin(x):
    # Coefficients of x^(2j+1) are positive and <= 1.
    assert -9*S <= 10*x.lo and 10*x.hi <= 9*S
    term = x
    total = interval(0)
    for j in range(260):
        total += term
        term = term*x*x*(2*j+1)**2/((2*j+2)*(2*j+3))
    return total + I(-S,S)*(interval(9)/10)**521*6

pi = 6*asin(interval(1)/2)
c = 1/sqrt(2)

def f(t):
    return 2*asin(c*sin(t/2))/pi

def fp(t):
    return cos(t/2)/pi/sqrt(1+cos(t/2)**2)
