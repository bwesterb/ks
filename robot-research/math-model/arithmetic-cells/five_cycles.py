"""110f. Exact five-cycles with squared norms 1,2,3,5,6 over Z[1/15]."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

D = dict(A=1, B=5, C=2, D=6, W=3)


def square(x):
    return isqrt(x.numerator)**2 == x.numerator and isqrt(x.denominator)**2 == x.denominator


def root(x):
    assert x >= 0 and square(x)
    return F(isqrt(x.numerator), isqrt(x.denominator))


def values(label):
    if label == 'W':
        return {F(1, 4), F(3, 4)}
    co = dict(A=F(3, 5), B=F(2, 3), C=F(1, 3), D=F(-1, 5))[label]
    out = set()
    a, b = F(1), co
    for _ in range(4):
        out.update([(1+b)/2, (1-b)/2])
        if label == 'A':
            s = root(1-b*b)
            out.update([(1+s)/2, (1-s)/2, F(1, 2)])
        a, b = b, 2*b*co-a
    return out


def canonical(row):
    return min(r[i:]+r[:i] for r in (row, row[::-1]) for i in range(5))


def possible():
    T = {x: k for k in D for x in values(k)}
    assert len(T) == sum(len(values(k)) for k in D) == 43
    rows = {}
    for a, b in product(T, repeat=2):
        t = (1-a)*(1-b)
        h = canonical((a, b, (1-a)*b/(1-t), t, (1-b)*a/(1-t)))
        if any(x not in T for x in h):
            continue
        assert all(x == (1-h[i-2])*(1-h[(i+2) % 5]) for i, x in enumerate(h))
        w = ''.join(T[x] for x in h)
        if all(square(x*D[w[i-1]]*D[w[(i+1) % 5]]) for i, x in enumerate(h)):
            assert w not in rows or rows[w] == h
            rows[w] = h
    assert len(rows) == 12
    return rows


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def cross(u, v):
    return tuple(u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3))


def scale(a, v):
    return tuple(a*x for x in v)


def perp_pair(d0, d1):
    for x, y in product(V[d0], V[d1]):
        if not dot(x, y):
            return x, y
    raise AssertionError


def realise(w, h):
    d = [D[k] for k in w]
    x, y = perp_pair(d[0], d[1])
    z = cross(x, y)

    def neighbour(u, n, t):
        a = root(n*t/dot(u, u))
        b = root(n*(1-t)/dot(z, z))
        return tuple(a*s+b*r for s, r in zip(u, z))

    v = neighbour(y, d[4], h[0])
    u = neighbour(x, d[2], h[1])
    q = cross(u, v)
    r = scale(root(F(d[3], 1)/dot(q, q)), q)
    X = [x, y, u, r, v]
    for i, a in enumerate(X):
        assert dot(a, a) == d[i] and not dot(a, X[i-1])
        for f in a:
            b = f.denominator
            while b % 3 == 0:
                b //= 3
            while b % 5 == 0:
                b //= 5
            assert b == 1
        j = (i+1) % 5
        assert dot(X[i-1], X[j])**2 == h[i]*d[i-1]*d[j]
    return X


def deficit(X, p):
    b = 0
    for i, x in enumerate(X):
        for y in X[:i]:
            u = dot(x, y).denominator
            k = 0
            while u % p == 0:
                u //= p
                k += 1
            b = max(b, k)
    return b


V = {d: [x for x in product(range(-2, 3), repeat=3) if dot(x, x) == d and x > (0, 0, 0)]
     for d in D.values()}


def in_one_cell():
    V0 = sum(V.values(), [])
    assert len(V0) == 37
    A = [{j for j, y in enumerate(V0) if not dot(x, y)} for x in V0]
    rows = Counter()
    for i, a in enumerate(A):
        for j, k in combinations(sorted(v for v in a if v > i), 2):
            for r in A[j]:
                if r <= i:
                    continue
                for s in A[r] & A[k]:
                    if s <= i or len({i, j, k, r, s}) < 5:
                        continue
                    X = [V0[u] for u in (i, j, r, s, k)]
                    h = tuple(F(dot(x, y)**2, dot(x, x)*dot(y, y))
                              for x, y in zip(X[-1:]+X[:-1], X[1:]+X[:1]))
                    rows[canonical(h)] += 1
    assert len(rows) == 6 and sum(rows.values()) == 96
    return rows


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    in_G = in_one_cell()
    rows = possible()
    words = Counter(map(canonical, rows))
    assert len(words) == 11 and words['AABDC'] == 2
    for w, h in sorted(rows.items()):
        for v, t in [(w, h), (w[::-1], h[::-1])]:
            for j in range(5):
                if v[j:]+v[:j] == w:
                    assert t[j:]+t[:j] == h
        X = realise(w, h)
        a, b = deficit(X, 3), deficit(X, 5)
        assert bool(in_G[h]) == (a == b == 0)
        print(w, *h, '|', a, b, '|', in_G[h])
