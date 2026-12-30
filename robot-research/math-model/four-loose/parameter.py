"""One real parameter for the ten active bases in 046d.

Polynomials are integer tuples in ascending degree. The empty tuple
is zero. A primitive remainder is sufficient for gcd over Q.
"""
from functools import lru_cache
from math import comb, gcd


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def poly(x):
    return x if isinstance(x, tuple) else (x,) if x else ()


def add(*args):
    a = [0]*max(len(poly(x)) for x in args)
    for x in args:
        for i, t in enumerate(poly(x)):
            a[i] += t
    return trim(a)


def neg(x):
    return tuple(-i for i in poly(x))


def mul(x, *args):
    a = poly(x)
    for y in args:
        b = poly(y)
        c = [0]*(len(a)+len(b)-1)
        for i, s in enumerate(a):
            for j, t in enumerate(b):
                c[i+j] += s*t
        a = trim(c)
    return a


def exact_div(x, y):
    a = list(x)
    c = [0]*(len(x)-len(y)+1)
    while len(a) >= len(y):
        k = len(a)-len(y)
        q, r = divmod(a[-1], y[-1])
        assert r == 0
        c[k] = q
        for i, t in enumerate(y):
            a[k+i] -= q*t
        trim(a)
    assert not a
    return trim(c)


def primitive(x):
    if not x:
        return ()
    k = gcd(*x) * (1 if x[-1] > 0 else -1)
    return tuple(c//k for c in x)


def remainder(x, y):
    while len(x) >= len(y):
        shifted = (0,)*(len(x)-len(y)) + mul(-x[-1], y)
        x = primitive(add(mul(x, y[-1]), shifted))
    return x


@lru_cache(None)
def common(x, y):
    a, b = primitive(x), primitive(y)
    while b:
        a, b = b, remainder(a, b)
    return a


def extremes(p):
    # Coefficient extrema after substituting u=(10000+16181s)/(10000+10000s)
    # and clearing the positive denominator to degree len(p)-1.
    v = [0]*len(p)
    for i, c in enumerate(p):
        for j in range(i+1):
            t = c*comb(i, j)*16181**j*10000**(len(p)-1-j)
            for k in range(len(p)-i):
                v[j+k] += t*comb(len(p)-1-i, k)
    return min(v), max(v)


U = (0, 1)
T = (-1, 0, 1)
V = (1, 1, -1)
EXCEPTION = (-1, -1, 0, 1)
NO = (1,)


@lru_cache(None)
def condition(p, exceptional):
    """Necessary root condition. NO rules out the whole parameter range."""
    if exceptional:
        return common(p, EXCEPTION)
    if not p:
        return ()
    p = primitive(p)
    for y in [U, (-1, 1), (1, 1), V, EXCEPTION]:
        while len(p) >= len(y) and not remainder(p, y):
            p = exact_div(p, y)
    lo, hi = extremes(p)
    return primitive(p) if lo < 0 < hi else NO


# Coordinates x denote the actual vector diag(sqrt(T),1,sqrt(V)) x.
RAYS = {
    '01': (0, U, 1), '12': (1, 0, 0), '23': (0, 0, 1),
    '34': (1, T, 0), '45': (-1, 1, -1),
    '06': (neg(V), neg(mul(T, V)), mul(U, T)), '36': (-1, 1, 0),
    '27': (0, 1, 0), '57': (V, 0, neg(T)),
    '08': ((1, 1), neg(V), U), '48': (neg(V), V, (0, 0, 1)),
    '19': (0, neg(V), U), '59': (-1, neg(U), -1),
    'a': (1, T, U), 'b': (1, 0, 1),
    'c': (V, (-1, -1, 2), (0, 1, -1)),
    'd': (-1, (0, -1, 1), (-1, 1)),
}


def dot(a, b):
    return add(mul(T, a[0], b[0]), mul(a[1], b[1]), mul(V, a[2], b[2]))


def minors(a, b):
    return tuple(add(mul(a[i], b[j]), mul(-1, a[j], b[i]))
                 for i, j in [(1, 2), (2, 0), (0, 1)])


def normal(a, b):
    return tuple(mul(s, p) for s, p in zip((V, mul(T, V), T), minors(a, b)))


def det(a, b, c):
    return add(*(mul(x, y) for x, y in zip(a, minors(b, c))))


def transversal(a, b, c):
    d = det(a, b, c)
    return add(mul(T, V, d, d), mul(-4, dot(a, b), dot(b, c), dot(c, a)))
