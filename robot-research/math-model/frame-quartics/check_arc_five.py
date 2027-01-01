"""Incidences and overlap in the five-basis two-terminal example of 101v."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

assert __debug__


class I:
    """Closed rational intervals. Only square roots need rounding."""
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(hi) if hi is not None else self.lo
        assert self.lo <= self.hi

    def __add__(self, y):
        y = interval(y)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        y = interval(y)
        values = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = interval(y)
        assert y.lo > 0
        return self * I(1/y.hi, 1/y.lo)

    def sqrt(self):
        scale = 10**18
        assert self.lo >= 0
        return I(F(isqrt(int(self.lo * scale**2)), scale),
                 F(1 + isqrt(int(self.hi * scale**2)), scale))


def interval(x):
    return x if isinstance(x, I) else I(x)


def add(*terms):
    return tuple(sum(col) for col in zip(*terms))


def mul(t, x):
    return tuple(t*a for a in x)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def unit(x):
    d = dot(x, x).sqrt()
    return tuple(a/d for a in x)


def project(x, normal):
    return unit(add(x, mul(-dot(x, normal), normal)))


def construct():
    r = I('.468')
    s = (1-r*r).sqrt()
    c = 2*r/(1+r*r)
    d = (1-r*r)/(1+r*r)
    w = (1-s*s*d*d).sqrt()

    def polynomial(z):
        u = w+s*c-2*s*z
        return u*u-4*r*r*c*z*(1-c*z)

    t = I('.5867953150', '.5867953151')
    assert polynomial(t.lo).lo > F(8, 10**11)
    assert polynomial(t.hi).hi < F(-8, 10**11)
    assert (w+s*c-2*s*t).lo > 0

    e, f = (I(1), I(0), I(0)), (I(0), I(1), I(0))
    x, y = (I(0), r, s), (c, I(0), d)
    m, q = (I(0), -s, r), (d, I(0), -c)
    A = unit(add(mul(2*r, e), mul(s, x)))
    B = unit(add(mul(d*t, y), mul(1-2*c*t, q),
                 mul(2*(c*t*(1-c*t)).sqrt(), f)))
    rays = [A, B, e, x, m, f, y, q]
    for h, a, b in [(B, e, y), (A, f, x), (B, x, y)]:
        z = unit(add(project(a, h), project(b, h)))
        rays.extend([z, project(b, z), project(a, z)])
    p = (2*r*d*(1-c*t)+s*(w-s*d*d*t))/((1+3*r*r)*(1+d*d*t*t)).sqrt()
    assert dot(A,B).lo <= p.hi and dot(A,B).hi >= p.lo
    return rays, p


def verify():
    rays, p = construct()
    assert F('.6324980358') < p.lo <= p.hi < F('.6324980361')
    bases = [tuple(range(i, i+3)) for i in range(2, 17, 3)]
    extra = {(0, 4), (0, 7), (0, 11), (1, 8), (1, 14), (2, 5),
             (2, 9), (3, 13), (3, 15), (5, 12), (6, 10), (6, 16)}
    edges = extra | {e for b in bases for e in combinations(b, 2)}
    for i, j in combinations(range(17), 2):
        a = dot(rays[i], rays[j])
        assert max(abs(a.lo), abs(a.hi)) < F('.977')
        if (i, j) in edges:
            assert a.lo <= 0 <= a.hi  # exact identity proved in 101v
        else:
            assert a.lo > F('.082') or a.hi < F('-.082')
    assert bases == [b for b in combinations(range(17), 3)
                     if set(combinations(b, 2)) <= edges]

    def count(on, required=bases, conflicts=extra):
        return sum(not (set(combinations(on+t, 2)) & conflicts)
                   for t in product(*required))

    counts = [count(on) for on in [(), (0,), (1,), (0, 1)]]
    assert counts == [103, 6, 35, 0]
    assert all(count((0, 1), conflicts=extra-{e}) > 0 for e in extra)
    assert all(count((0, 1), required=[x for x in bases if x != b]) > 0
               for b in bases)
    print("rays", len(rays), "bases", len(bases), "extras", len(extra))
    print("states 00 10 01 11", *counts)


if __name__ == "__main__":
    verify()
