"""091r. Exact check of the seven-centre example."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import isqrt


@dataclass(frozen=True)
class I:
    lo: F
    hi: F

    def __add__(x, y):
        y = interval(y)
        return I(x.lo+y.lo, x.hi+y.hi)

    __radd__ = __add__

    def __neg__(x):
        return I(-x.hi, -x.lo)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return y + (-x)

    def __mul__(x, y):
        y = interval(y)
        c = [u*v for u in (x.lo, x.hi) for v in (y.lo, y.hi)]
        return I(min(c), max(c))

    __rmul__ = __mul__

    def __truediv__(x, y):
        y = interval(y)
        assert y.lo > 0
        return x*I(1/y.hi, 1/y.lo)

    def __rtruediv__(x, y):
        return interval(y)/x


def interval(x):
    return x if isinstance(x, I) else I(F(x), F(x))


def sqrt(x):
    x = interval(x)
    assert x.lo > 0
    q = 10**12
    a = isqrt(x.lo*q*q//1)
    b = isqrt(x.hi*q*q//1)+1
    assert a*a <= x.lo*q*q <= x.hi*q*q <= b*b
    return I(F(a, q), F(b, q))


t, u = F(4, 5), F(5, 2)
S = I(F(19681089, 10**8), F(19681090, 10**8))


def parameters(s):
    r = (1+s*t)*(1+t*u)*u/((1+s*s)*(1+t*t)*(1+u*u))
    d = sqrt(1+1/(r*r))
    f = r*r*r*r*(1-s*s)*(1+t*d)*(1+u*d) - (1+t*u)
    return r, d, f


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), interval(0))


def scale(x, c):
    return tuple(c*a for a in x)


def check():
    assert parameters(S.lo)[2].hi < 0 < parameters(S.hi)[2].lo
    r, d, _ = parameters(S)
    assert t < d.lo <= d.hi < u
    W = [(1, S), (1, t), (1, u), (0, 1), (1, -u), (1, -t), (1, -S)]
    roots = [(1/r, 0), (-r, -r*d), (-r, r*d)]
    rays = {'X': (0, 0, 1)}
    edges = set()
    triples = set()

    def edge(a, b):
        edges.add(frozenset((a, b)))

    def frame(*r):
        triples.add(frozenset(r))
        for a, b in combinations(r, 2):
            edge(a, b)

    for j, (a, b) in enumerate(W):
        rays[f'H{j}'] = (-b, a, 0)
        edge('X', f'H{j}')
    frame('R0', 'R1', 'R2')
    for i, start in enumerate([0, 2, 5]):
        v = roots[i]
        prev = f'R{i}'
        rays[prev] = (*v, 1)
        for k in range(7):
            j = (start+k) % 7
            w = W[j]
            v = scale(w, dot(v, w)/dot(w, w))
            mate = scale(v, -1/dot(v, v))
            left, right = f'L{i}{j}', f'M{i}{j}'
            rays[left] = (*v, 1)
            rays[right] = (*mate, 1)
            frame(f'H{j}', left, right)
            edge(prev, right)
            prev = left
        edge(prev, f'R{i}')

    # Every listed edge follows identically from the construction.
    # Check all nonedges and absence of additional geometric triples.
    for a, b in combinations(rays, 2):
        test = dot(rays[a], rays[b])
        if frozenset((a, b)) not in edges:
            assert test.hi < -F(1, 1000) or test.lo > F(1, 1000)
        else:
            assert test.lo <= 0 <= test.hi
    adj = {a: frozenset(b for b in rays if frozenset((a, b)) in edges)
           for a in rays}
    assert len(set(adj.values())) == len(rays)
    assert {frozenset((a, b, c)) for a, b, c in combinations(rays, 3)
            if a in adj[b] and b in adj[c] and c in adj[a]} == triples
    assert (len(rays), len(edges), len(triples)) == (53, 97, 22)
    print('rays', len(rays), 'pairs', len(edges), 'bases', len(triples))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
