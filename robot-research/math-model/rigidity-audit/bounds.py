"""Integer enclosures and a polynomial sign test for signed word equations."""
from functools import cache
from itertools import product

from words import HALF, primitive


class Polynomial(dict):
    """Keys give degrees in r,t,x."""
    def __init__(self, value):
        super().__init__({(0, 0, 0): value} if isinstance(value, int) else value)

    def __add__(self, other):
        result = Polynomial(self)
        for key, z in Polynomial(other).items():
            result[key] = result.get(key, 0) + z
            if not result[key]:
                del result[key]
        return result

    __radd__ = __add__

    def __mul__(self, other):
        result = Polynomial({})
        for (i, j, k), x in self.items():
            for (p, q, s), y in Polynomial(other).items():
                key = (i+p, j+q, k+s)
                result[key] = result.get(key, 0) + x*y
        return result

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return other + (-1)*self


@cache
def factors(g, half):
    r = Polynomial({(1, 0, 0): 1})
    t = Polynomial({(0, 1, 0): 1})
    x = Polynomial({(0, 0, 1): 1})
    if not half:
        f = 1+r+r*t
        head = (r, t, 1+r, 1+t, 1+r*t, f, x, 1-x)
        tail = (
            (f+x*x*r*r*t, f+x*r*r*t, f-x*r, 1+x*r*t),
            (f+x*x*t, f+x*t, f-x*r*t, r+x),
            (f*t+x*x, f*t+x, f-x, t+x)
        )
    else:
        q = 1+t
        head = (Polynomial(1), t, 2+t, q, 1+2*t, Polynomial(2), x, 1-x)
        tail = (
            (2*q*q+x*x*t, 2*q*q+x*t, 2*q-x, q+x*t),
            (2+x*x*t, 2+x*t, 2*q-x*t, 1+x*q),
            (2*t+x*x, 2*t+x, 2-x, t+x)
        )
    return head + tail[g]  # The tail has exponent zero when g=-1.


@cache
def exponents(g, half, power):
    if not half:
        return power
    r, t, rp, tp, rtp, f, x, y, a, b, c, d = power
    # Clear all powers of q=1+t introduced by substituting r=1/q.
    q = tp-r-rp-rtp - (2*(a+b)+c+d, c+d, 0)[g]
    return (0, t, rp, q, rtp, f, x, y, a, b, c, d)


@cache
def split(g, half, e):
    eq = primitive(exponents(g, half, e))
    polynomials = factors(g, half)
    degree = sum(a * max(map(sum, p)) for a, p in zip(eq, polynomials))
    return (degree, tuple((i, a) for i, a in enumerate(eq) if a > 0),
            tuple((i, -a) for i, a in enumerate(eq) if a < 0))


@cache
def difference(g, half, e):
    def expand(monomial):
        result = Polynomial(1)
        for index, power in monomial:
            for _ in range(power):
                result *= factors(g, half)[index]
        return result

    _, a, b = split(g, half, e)
    return expand(a) - expand(b)


@cache
def transform(l, h, w, degree, power):
    """Coefficients of (l+h*z)^power * (w+w*z)^(degree-power)."""
    row = [1]
    for j in range(degree):
        a, b = (l, h) if j < power else (w, w)
        row = [a*x+b*y for x, y in zip([*row, 0], [0, *row])]
    return tuple((i, x) for i, x in enumerate(row) if x)


def possible_zero(poly, lo, hi, w):
    # Under u = (l+h*z)/(w+w*z), each interior coordinate corresponds to z>0.
    faces = []
    for axis, (l, h) in enumerate(zip(lo, hi)):
        d = max((key[0] for key in poly), default=0)
        new = {}
        for (i, j, k), coeff in poly.items():
            for t, val in transform(l, h, w, d, i):
                key = j, k, t
                new[key] = new.get(key, 0) + coeff*val
        poly = {k: v for k, v in new.items() if v}
        allowed = ({0} if l else set()) | ({d} if axis != 2 or h != w else set())
        faces.append(allowed or {-1})
    if not poly or min(poly.values()) < 0 < max(poly.values()):
        return True
    # It suffices to check faces fixing as many coordinates as possible.
    for face in product(*faces):
        if not any(all(i == -1 or i == j for i, j in zip(face, key)) for key in poly):
            return True
    return False


@cache
def evaluations(g, half):
    return tuple(tuple((a, i, j, k, max(map(sum, p))-i-j-k)
                       for (i, j, k), a in p.items()) for p in factors(g, half))


def corner(g, half, point, other_x, w):
    r, t, x = point
    out = []
    for idx, terms in enumerate(evaluations(g, half)):
        # 1-x and C decrease in x. All factors increase weakly in r,t.
        z = other_x if idx in (7, 10) else x
        out.append(sum(a*r**i*t**j*z**k*w**m for a, i, j, k, m in terms))
    return out


class Box:
    def __init__(self, g, half, lo, hi, w, sharp=False):
        self.g, self.half, self.w = g, half, w
        self.lo, self.hi, self.sharp = lo, hi, sharp
        self.low = corner(g, half, lo, hi[2], w)
        self.high = corner(g, half, hi, lo[2], w)
        self.memo = {}

    def possible(self, eq):
        key = primitive(eq)
        if key not in self.memo:
            self.memo[key] = self.test(key)
        return self.memo[key]

    def test(self, eq):
        if not self.half and eq == HALF:
            return False
        d, a, b = split(self.g, self.half, eq)
        lo = hi = self.w ** max(0, -d)
        bot = top = self.w ** max(0, d)
        for index, power in a:
            lo *= self.low[index]**power
            hi *= self.high[index]**power
        for index, power in b:
            bot *= self.low[index]**power
            top *= self.high[index]**power
        if lo > top or hi < bot:
            return False
        return not self.sharp or possible_zero(difference(self.g, self.half, eq),
                                               self.lo, self.hi, self.w)

    def inside(self, outer):
        return (self.g == outer.g and self.half == outer.half and
                all(l*outer.w >= a*self.w and h*outer.w <= b*self.w
                    for l, h, a, b in zip(self.lo, self.hi, outer.lo, outer.hi)))
