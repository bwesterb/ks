"""Exact coordinates and contact enumeration for 057g.

Coordinates (u,v,w) represent (t*u, b*v, w) in Euclidean space.
All exact arithmetic takes place in Q(sqrt(2)). Output is the input
of seven_area.cpp. Run with assertions enabled.
"""
from itertools import combinations
from math import gcd
from collections import Counter


class K:
    """(a+b sqrt(2))/d, normalized with d > 0."""
    __slots__ = ("a", "b", "d")

    def __init__(self, a, b=0, d=1):
        assert d
        g = gcd(a, b, d) * (1 if d > 0 else -1)
        self.a, self.b, self.d = a//g, b//g, d//g

    def __neg__(self):
        return K(-self.a, -self.b, self.d)

    def __add__(x, y):
        if isinstance(y, int):
            return K(x.a+x.d*y, x.b, x.d)
        return K(x.a*y.d+x.d*y.a, x.b*y.d+x.d*y.b, x.d*y.d)

    __radd__ = __add__

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return (-x) + y

    def __mul__(x, y):
        if isinstance(y, int):
            return K(x.a*y, x.b*y, x.d)
        return K(x.a*y.a + 2*x.b*y.b, x.a*y.b + x.b*y.a, x.d*y.d)

    __rmul__ = __mul__

    def __truediv__(x, y):
        return x * (1/K(y) if isinstance(y,int) else 1/y)

    def __rtruediv__(x, y):
        return K(x.a*x.d, -x.b*x.d, x.a*x.a-2*x.b*x.b) * y

    def __bool__(x):
        return bool(x.a or x.b)

    def __hash__(x):
        return hash((x.a, x.b, x.d))

    def __eq__(x, y):
        return isinstance(y, K) and (x.a,x.b,x.d) == (y.a,y.b,y.d)

    def sign(x):
        if x.a >= 0 and x.b >= 0:
            return int(bool(x))
        if x.a <= 0 and x.b <= 0:
            return -1
        return 1 if (x.a*x.a > 2*x.b*x.b) == (x.a > 0) else -1


B = K(2, 1)
W = B/(B+2)
t2 = W/(B*B)
b2 = B-t2
metric = (t2, b2, K(1))
assert min(v.sign() for v in metric) == 1


def dot(x, y):
    return sum(a*b*c for a, b, c in zip(x, y, metric))


def ray(x):
    first = next(c for c in x if c)
    return tuple(c/first for c in x)


def cross(x, y):
    a,b,c = x
    u,v,w = y
    return ray(((b*w-c*v)/t2, (c*u-a*w)/b2, a*v-b*u))


def finite(p):
    return ray((*p,K(1)))


def horizontal(p):
    return ray((*p,K(0)))


def scaled(p, a):
    return tuple(x*a for x in p)


def normal(p):
    u,v = p
    return horizontal((-v*b2,u*t2))


def mate(p):
    u,v = p
    return finite(scaled(p, -1/(u*u*t2+v*v*b2)))


def geometry():
    a = (1/t2, K(0))
    b = (K(-1), K(1))
    c = (K(-1), (1/B-W)/(B-W))
    d = (K(-1), -(1+W)/(B-W))
    g = (-B*B, (B-W)/b2)
    e = (-1/(B*t2), K(0))
    x = (K(0), K(0), K(1))
    return [
        (finite(a), normal(a), mate(a)),
        (finite(b), mate(b), normal(b)),
        (finite(c), mate(c), normal(c)),
        (finite(d), finite(g), finite(scaled(c,-B))),
        (finite(e), finite(scaled(g,-1/B)), finite(scaled(d,-B))),
        (x,normal(d),horizontal(d)),
        (x,normal(g),horizontal(g)),
    ]


frames = geometry()
old = list(dict.fromkeys(r for frame in frames for r in frame))
pattern = ["-000111","0-11022","01-2022","012-201","0120-21","00011-0","000110-"]


def contacts(f, g):
    if not set(f).isdisjoint(g):
        return []
    p = [(i,j) for i in range(3) for j in range(3) if not dot(f[i],g[j])]
    assert len(p) <= 1
    return p


def check():
    assert len(old) == 20
    assert all(not dot(x,y) for f in frames for x,y in combinations(f,2))
    assert sum(all(not dot(x,y) for x,y in combinations(f,2))
               for f in combinations(old,3)) == 7
    for i,j in combinations(range(7),2):
        p = contacts(frames[i],frames[j])
        if (i,j) == (5,6):
            assert not p and frames[5][0] == frames[6][0]
        else:
            assert p == [(int(pattern[i][j]), int(pattern[j][i]))]


def additional_frames():
    poles = {cross(x,y) for x,y in combinations(old,2)}
    assert len(poles) == 88
    # Frames without two informative slots have at most three contacts.
    for p in poles:
        touched = [i for i,f in enumerate(frames)
                   if p not in f and any(not dot(p,y) for y in f)]
        assert len(touched) <= 3
    seen = set(map(frozenset, frames))
    for p in poles:
        for q in old:
            if p == q:
                continue
            r = cross(p,q)
            f = (p,r,cross(p,r))
            key = frozenset(f)
            if key in seen:
                continue
            seen.add(key)
            assert len(key) == 3 and all(not dot(x,y) for x,y in combinations(f,2))
            if sum(len(contacts(g,f)) for g in frames) >= 4:
                yield f


def approximate(x):
    """Truncate the true unit vector at scale 10^7, coordinate by coordinate."""
    size = 10**7
    s = dot(x,x)
    ans = []
    for c,w in zip(x,metric):
        z = c*c*w/s * (size*size)
        l,h = 0,size+1
        while h > l+1:
            m = (l+h)//2
            if (z-m*m).sign() < 0:
                h = m
            else:
                l = m
        assert (z-l*l).sign() >= 0 and (z-h*h).sign() < 0
        ans.append(c.sign()*l)
    return ans


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check()
    extra = list(additional_frames())
    counts = Counter(sum(len(contacts(g,f)) for g in frames) for f in extra)
    assert counts == {4: 97, 5: 3}, counts
    print(len(extra))
    for f in frames+extra:
        for x in f:
            print(*approximate(x))
        for g in frames:
            c = contacts(g,f)
            print(*c[0] if c else (-1,-1))


if __name__ == "__main__":
    main()
