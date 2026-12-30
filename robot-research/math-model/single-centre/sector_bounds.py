"""Exact box arithmetic for 024d. All factors are positive on the true domain."""
from functools import cache
from itertools import product
from math import comb

from paths import primitive, inv, mul


# First six factors as in 024c. Then x, 1-x, A, B, C, D.
r, t, rp, tp, rtp, F, x, y, A, B, C, D = (
    tuple(int(i == j) for j in range(12)) for i in range(12))
N = ((0,) * 12, r, mul(r, t))
M = (mul(r, tp), rtp, rp)
HALF = primitive(M[0])


@cache
def ratio(a, b):
    return primitive(mul(a, inv(b)))


@cache
def both(a, b):
    return ratio(a, b), primitive(mul(a, b))


def factors(g, r, t, x):
    """These use only +,-,* and work with rational numbers and polynomials."""
    f = 1+r+r*t
    if g == 0:
        a, b, c, d = f+x*x*r*r*t, f+x*r*r*t, f-x*r, 1+x*r*t
    if g == 1:
        a, b, c, d = f+x*x*t, f+x*t, f-x*r*t, r+x
    if g == 2:
        a, b, c, d = f*t+x*x, f*t+x, f-x, t+x
    return (r, t, 1+r, 1+t, 1+r*t, f, x, 1-x, a, b, c, d)


def scaled(g, i, j, k, w):
    """Factors at (i,j,k)/w, multiplied by w to the powers below."""
    f = w*w+i*w+i*j
    if g == 0:
        a, b, c, d = (f*w**4+k*k*i*i*j*w, f*w**3+k*i*i*j*w,
                      f*w-k*i*w, w**3+k*i*j)
    if g == 1:
        a, b, c, d = ((f*w+k*k*j)*w**3, (f+k*j)*w**3,
                      f*w-k*i*j, (i+k)*w*w)
    if g == 2:
        a, b, c, d = ((f*j+k*k*w)*w**3, (f*j+k*w*w)*w**2,
                      f*w-k*w*w, (j+k)*w*w)
    return [i, j, w+i, w+j, w*w+i*j, f, k, w-k, a, b, c, d]


POWERS = (1, 1, 1, 1, 2, 2, 1, 1, 6, 5, 3, 3)


class Box:
    def __init__(self, g, lo, hi, w, sharp=False):
        self.g, self.lo, self.hi, self.w = g, lo, hi, w
        self.half = len(lo) == 2
        self.sharp = sharp
        if self.half:
            # r = 1/(1+t). Enclose r and t independently for the fast check.
            j, k = lo
            b, c = hi
            m = (w+j)*(w+b)
            lo, hi, w = (w*w*(w+j), j*m, k*m), (w*w*(w+b), b*m, c*m), w*m
        self.den = w
        self.lower, self.upper = scaled(g, *lo, w), scaled(g, *hi, w)
        # 1-x and C are decreasing in x.
        self.lower[7], self.upper[7] = self.upper[7], self.lower[7]
        self.lower[10] = scaled(g, lo[0], lo[1], hi[2], w)[10]
        self.upper[10] = scaled(g, hi[0], hi[1], lo[2], w)[10]
        self.memo = {}

    def compare(self, eq, upper):
        low, high = (self.upper, self.lower) if upper else (self.lower, self.upper)
        degree = sum(e*d for e, d in zip(eq, POWERS))
        a = self.den ** max(0, -degree)
        b = self.den ** max(0, degree)
        for power, s, t in zip(eq, low, high):
            if power > 0:
                a *= s**power
            elif power < 0:
                b *= t**(-power)
        return a-b

    def possible(self, eq):
        if eq not in self.memo:
            ok = (self.half or eq != HALF) and self.compare(eq, False) <= 0 <= self.compare(eq, True)
            if ok and self.sharp:
                ok = may_vanish(difference(self.g, self.half, eq), self)
            self.memo[eq] = ok
        return self.memo[eq]

    def inside(self, outer):
        return (self.g == outer.g and self.half == outer.half and
                all(x*outer.w >= y*self.w for x, y in zip(self.lo, outer.lo)) and
                all(x*outer.w <= y*self.w for x, y in zip(self.hi, outer.hi)))


class Poly(dict):
    """Sparse polynomials with integer coefficients, variables r,t,x."""

    def __init__(self, value):
        super().__init__({(0, 0, 0): value} if isinstance(value, int) else value)

    def __add__(self, other):
        result = Poly(self)
        for k, v in Poly(other).items():
            result[k] = result.get(k, 0)+v
            if result[k] == 0:
                del result[k]
        return result

    __radd__ = __add__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        result = Poly({})
        for (i, j, k), v in self.items():
            for (p, q, s), u in Poly(other).items():
                key = (i+p, j+q, k+s)
                result[key] = result.get(key, 0)+u*v
        return result

    __rmul__ = __mul__


@cache
def difference(g, half, eq):
    r = Poly({(1, 0, 0): 1})
    t = Poly({(0, 1, 0): 1})
    x = Poly({(0, 0, 1): 1})
    if half:
        # The sharp check on the half slice is used only at g = 2.
        assert g == 2
        a, b, c, d, e, f, *tail = eq
        eq = (b, d-a-c-e, c, e, f, *tail)
        base = (t, 1+t, 2+t, 1+2*t, Poly(2), x, 1-x,
                2*t+x*x, 2*t+x, 2-x, t+x)
    else:
        base = factors(g, r, t, x)
    left, right = Poly(1), Poly(1)
    for factor, exponent in zip(base, eq):
        for _ in range(max(0, exponent)):
            left *= factor
        for _ in range(max(0, -exponent)):
            right *= factor
    return left-right


@cache
def matrix(l, h, w, d):
    """Row i is the coefficient list of (l+h z)^i * (w+w z)^(d-i)."""
    rows = []
    for i in range(d+1):
        row = [0]*(d+1)
        for j in range(i+1):
            for k in range(d-i+1):
                row[j+k] += comb(i, j)*l**(i-j)*h**j*comb(d-i, k)*w**(d-i)
        rows.append([(k, v) for k, v in enumerate(row) if v])
    return rows


def may_vanish(p, box):
    """One-sign coefficient test on the interior and all admissible faces."""
    lo, hi, w = box.lo, box.hi, box.w
    if box.half:
        lo, hi = (0, *lo), (w, *hi)  # polynomial is independent of r
    faces = []
    for axis, (l, h) in enumerate(zip(lo, hi)):
        d = max((key[0] for key in p), default=0)
        rows = matrix(l, h, w, d)
        q = {}
        for (i, j, k), v in p.items():
            for z, coeff in rows[i]:
                key = (j, k, z)
                q[key] = q.get(key, 0)+v*coeff
        p = {k: v for k, v in q.items() if v}
        faces.append({-1} | ({0} if l > 0 else set()) |
                     ({d} if axis < 2 or h < w else set()))
    if not p or min(p.values()) < 0 < max(p.values()):
        return True
    for i, j, k in product(*faces):
        if not any((i == -1 or i == a) and (j == -1 or j == b) and
                   (k == -1 or k == c) for a, b, c in p):
            return True
    return False
