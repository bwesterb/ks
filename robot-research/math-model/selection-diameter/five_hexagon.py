"""Exact interval check for the six-cycle in pattern 13 of 027g, see 088f."""
from collections import Counter
from math import isqrt

assert __debug__
U = 1 << 42


class I:
    """Closed interval [l/U,h/U]. A single integer argument embeds it exactly."""

    __slots__ = ('l', 'h')

    def __init__(self, lo, hi=None):
        if hi is None:
            self.l = self.h = lo * U
        else:
            assert lo <= hi
            self.l, self.h = lo, hi

    def __neg__(a):
        return I(-a.h, -a.l)

    def __add__(a, b):
        if type(b) is int:
            return I(a.l + b*U, a.h + b*U)
        if type(b) is not I:
            return NotImplemented
        return I(a.l + b.l, a.h + b.h)

    __radd__ = __add__

    def __sub__(a, b):
        return a + -b

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        if type(b) is int:
            b = I(b)
        if type(b) is not I:
            return NotImplemented
        products = a.l*b.l, a.l*b.h, a.h*b.l, a.h*b.h
        return I(min(products)//U, -(-max(products)//U))

    __rmul__ = __mul__

    def inv(a):
        assert a.l > 0
        return I(U*U//a.h, -(-U*U//a.l))

    def __truediv__(a, b):
        return a * (I(b) if type(b) is int else b).inv()

    def sqrt(a):
        assert a.l > 0
        return I(isqrt(U*a.l), isqrt(U*a.h) + 1)

    def mid(a):
        c = (a.l + a.h)//2
        return I(c, c)

    def width(a):
        return a.h - a.l


class D:
    """Interval value and a list of first derivatives, with nesting allowed."""

    __slots__ = ('v', 'd')

    def __init__(self, v, d):
        self.v, self.d = v, d

    def __neg__(a):
        return D(-a.v, [-x for x in a.d])

    def __add__(a, b):
        if type(b) is not D:
            return D(a.v + b, a.d)
        assert len(a.d) == len(b.d)
        return D(a.v + b.v, [x + y for x, y in zip(a.d, b.d)])

    __radd__ = __add__

    def __sub__(a, b):
        return a + -b

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        if type(b) is not D:
            return D(a.v * b, [x*b for x in a.d])
        assert len(a.d) == len(b.d)
        return D(a.v*b.v, [x*b.v + a.v*y for x, y in zip(a.d, b.d)])

    __rmul__ = __mul__

    def inv(a):
        y = a.v.inv()
        factor = -y*y
        return D(y, [x*factor for x in a.d])

    def __truediv__(a, b):
        return a * b.inv()

    def sqrt(a):
        y = a.v.sqrt()
        factor = (y*2).inv()
        return D(y, [x*factor for x in a.d])


K2 = I(5).sqrt() - 2
K = K2.sqrt()
T = (K2 + 1)/2
R = I(11)/20


def certificate(s, P, Q, w):
    r = K*(1-s)
    f = K2*s*(2-s)
    e = f + P + Q + w
    x = (1-f-Q).sqrt()
    y = (1+f+Q+w).sqrt()
    z = (K2-w).sqrt()
    A = 1+K2+f+Q
    B = 1+K2-f-Q
    u = (1-P-w).sqrt()
    v = (1-Q-w).sqrt()
    E = (1+P+w).sqrt()
    F = (1+Q+w).sqrt()
    t = (K2+e).sqrt()
    a = (u*z+t*y)/A
    c = (u*y-t*z)/A
    b = (v*z+r*x)/B
    d = (v*x-r*z)/B
    G = 2+T-c-(c-T)*(c-T)-y-u
    H = 2+T-d-(d-T)*(d-T)-x-v
    W = a*e*(y*r+K*F) - b*f*(x*t+K*E) - c*d*e*f
    return W - R*(G+H) - Q*G*(I(1)/2)


def sign_table():
    """Lower bounds in thousandths for the two possible sign obstructions."""
    for lo, hi, cut, first, second in (
        (0, 37000, 0, None, 3),
        (37000, 40000, 6000, 2, 5),
        (40000, 41000, 7214, 6, None),
        (41000, 44000, 6214, 12, None),
        (44000, 47300, 3214, 46, None),
    ):
        L, R, p = [I(t)/100000 for t in (lo, hi, cut)]
        x, y = (1-R).sqrt(), (1+L).sqrt()
        u, v = (1-p).sqrt(), (1-K2+p).sqrt()
        c = (u*y-K*(K2+R+p).sqrt()) / (1+R+K2)
        d = x / (1-R+K2).sqrt()
        for dot, total, margin in ((c, y+u, first), (d, x+v, second)):
            if margin is not None:
                assert dot.l*100 > 39*U
                bound = 2*K*dot.sqrt() + 2*(1-dot).sqrt()
                assert 1000*(total-bound).l > margin*U
        if second is None:
            assert (2*K2-L-p).h < 0


def near_zero():
    """Differentiate the line restriction twice. Its first two Taylor terms vanish."""
    for j in range(4):
        interval = I(j*U//256, (j+1)*U//256)
        x = D(D(interval, [I(1)]), [D(I(1), [I(0)])])
        value = certificate(x, I(0), I(0), I(0))
        assert value.d[0].d[0].l > 0


counts = Counter()


def visit(box):
    s, p, q, w = box
    if p.l + q.l + 2*w.l > K2.h:
        counts['outside'] += 1
        return
    if p.h == q.h == w.h == 0 and s.h <= U//64:
        counts['line'] += 1
        return

    active = [i for i in range(4) if box[i].width()]
    args = [D(x, [I(int(i == j)) for j in active])
            for i, x in enumerate(box)]
    J = certificate(*args)
    if J.v.l > 0:
        counts['natural'] += 1
        return

    # Mean-value enclosure, centred at a dyadic point of the box.
    centre = [x.mid() for x in box]
    lower = certificate(*centre).l
    for i, derivative in zip(active, J.d):
        lower += ((box[i]-centre[i])*derivative).l
    if lower > 0:
        counts['slope'] += 1
        return

    # Reducing any of P,Q,w preserves the domain. The s interval is independent.
    face = box[:]
    for i, derivative in zip(active, J.d):
        if derivative.l >= 0:
            face[i] = I(box[i].l, box[i].l)
        elif i == 0 and derivative.h <= 0:
            face[i] = I(box[i].h, box[i].h)
    if face != box:
        counts['face'] += 1
        visit(face)
        return

    i = max(active, key=lambda i: box[i].width() * (1 if i == 0 else 6))
    mid = centre[i].l
    assert box[i].l < mid < box[i].h
    left, right = box[:], box[:]
    left[i] = I(box[i].l, mid)
    right[i] = I(mid, box[i].h)
    counts['split'] += 1
    visit(left)
    visit(right)


if __name__ == '__main__':
    sign_table()
    near_zero()
    visit([I(0,U), I(0,K2.h), I(0,K2.h), I(0,K2.h//2 + 1)])
    print(counts)
