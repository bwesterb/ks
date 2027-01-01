"""Closed interval calculation for the BCE region of 064zn.

All endpoints are integers in units of 2**-34. No floating point.
A positive return is a request to split, zero certifies the box.
"""

from collections import Counter

S = 1 << 34


class Interval:
    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, x):
        if type(x) is int:
            x = constant(x)
        return Interval(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        if type(x) is int:
            x = constant(x)
        products = (self.lo*x.lo, self.lo*x.hi, self.hi*x.lo, self.hi*x.hi)
        return Interval(min(products)//S, -(-max(products)//S))

    __rmul__ = __mul__

    def __truediv__(self, x):
        assert x.lo > 0
        return self * Interval(S*S//x.hi, -(-S*S//x.lo))

    def __rtruediv__(self, x):
        return constant(x) / self


def constant(x):
    return Interval(S*x, S*x)


def test(v, r, z):
    L = 1 + v*v
    M = z + v
    t = (r - v)/(1 + r*r)
    if 8*t.hi < S or 2*t.lo > S:
        return 0
    t = Interval(max(t.lo, S//8), min(t.hi, S//2))
    P = M*t/(L + M*t)
    K = 1 - P
    if P.lo <= 0 or K.lo <= 0:
        return 1
    H = 1 + K*z*z
    w = (1 - v*z)/M
    if w.lo <= 0:
        return 1
    if (H*w - z).lo > 0:
        return 0
    m = P/z
    if (v*(1 + K/P*m*m) - m).lo > 0:
        return 0

    Z = L*(1 + t/M)
    G = 1 - K*z*(v+t)
    h = L/t + v
    j = P*w
    # In order A, the extreme D, and the axis at B.
    ell = [constant(0), 1/z, r]
    beta = [-z, 1/z-z, r]
    lam = [t, t+m, j+P*r]

    for a, e in zip(ell, lam):
        if (1-a*j).lo <= 0 or (h-a).lo <= 0 or (1-w*e/Z).lo <= 0:
            return 2

    for i in range(3):
        for k in range(3):
            a, d, e = ell[i], beta[i], lam[i]
            u, f, g = ell[k], beta[k], lam[k]
            raw = 1 + P*a*u + (P/K if i < 2 and k < 2 else 0)
            if (raw - e*g/(P*Z)).lo <= 0:
                return 3
            Q = 1 + P*a*f/H
            R = 1 + P*d*f/H
            if Q.lo <= 0 or R.lo <= 0:
                return 4
            if (1 + P*a*u - (w+a)*g/Z).lo <= 0:
                return 5
            if (R - (w+d*G/H)*g/Z).lo <= 0:
                return 6
            if (Q - (w+f/H)*e/Z).lo <= 0:
                return 7
            if (Q - (w+a*G/H)*g/Z).lo <= 0:
                return 8
            if (Q - P*(w+a)*(w+f*G/H)/Z).lo <= 0:
                return 9
    return 0


def run():
    count = Counter()
    depth = 0
    domain = (Interval(0, S//2), Interval(0, 8*S), Interval(S//2, 5*S//4))
    todo = [(domain, 0)]
    while todo:
        box, level = todo.pop()
        code = test(*box)
        count[code] += 1
        if code:
            depth = max(depth, level + 1)
            j = max(range(3), key=lambda k: (box[k].hi-box[k].lo)*(3, 1, 3)[k])
            a, b = box[j].lo, box[j].hi
            c = (a+b)//2
            assert a < c < b
            for part in Interval(a, c), Interval(c, b):
                todo.append((box[:j]+(part,)+box[j+1:], level+1))
    print(count, depth)
    assert count[0] == 15871 and depth == 21


if __name__ == "__main__":
    run()
