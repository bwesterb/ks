"""Exact separation and decomposition of five pentagon diagonals, stdlib only.

Input x[i] is the squared cosine between rays i-1 and i+1. Use Fraction
or int. separate(x) returns a violated integer inequality (a,b), a.x <= b,
or None if x is in the closed convex hull. Run directly for self-tests.
"""
from fractions import Fraction as F
from math import gcd, lcm
from itertools import product

def coords(x):
    d = 2 - sum(x)
    w = tuple(1 - x[i-1] - x[(i+1)%5] - d for i in range(5))
    return d, w

def inverse(d, w):
    return tuple(d + w[i-2] + w[i-3] for i in range(5))

def test_cut(x, a, b):
    return sum(t*s for t, s in zip(x, a)) > b

def standard_form(c, k):
    """Translate c.w >= k D into a.x <= b."""
    a = [-k - c[i] - c[i-2] - c[i-3] for i in range(5)]
    b = -2*k - sum(c)
    m = lcm(*(F(t).denominator for t in a+[b]))
    A = [int(m*t) for t in a+[b]]
    g = gcd(*A)
    return tuple(t//g for t in A[:5]), A[-1]//g

def tangent(i, p, q):
    """Tangent to z_i >= 1/p + 1/q + 1/(pq) at z_(i+2)=p, z_(i+3)=q."""
    p, q = F(p), F(q)
    assert p > 0 and q > 0
    c = [0]*5
    c[i] = 1
    c[i-3] = (1 + 1/q)/p**2
    c[i-2] = (1 + 1/p)/q**2
    return standard_form(c, 2/p+2/q+3/(p*q))

def separate(x):
    if len(x) != 5:
        raise ValueError('Expect five diagonals')
    d, w = coords(tuple(map(F, x)))
    if d < 0:
        return (1,)*5, 2
    if min(w) < 0:
        return standard_form([int(i == w.index(min(w))) for i in range(5)], 0)
    if d == 0:
        return None
    if min(w) == 0:
        # w_j * w_(j+2) >= D^2. Support at z_j = 1/(1+z_(j+2)).
        j = w.index(0)
        t = 1/(1+w[j-3]/d)
        c = [0]*5
        c[j], c[j-3] = 1, t*t
        return standard_form(c, 2*t)
    z = [v/d for v in w]
    for i, t in enumerate(z):
        p, q = z[i-3], z[i-2]
        if t*p*q < p+q+1:
            return tangent(i, p, q)
    return None

def surface(p, q):
    p, q = F(p), F(q)
    return p, q, (1+q)/p, (1+p+q)/(p*q), (1+p)/q

def decompose(x):
    """Return pairs of weight and a point on the surface or a folded vertex."""
    d, w = coords(tuple(map(F, x)))
    assert separate(x) is None
    parts = []
    if d:
        a, b, c, e, f = [v/d for v in w]
        y = surface(min(a, b*f-1), min(b, a*c-1))
        h = 1/(3+sum(y))
        parts.append((d/h, inverse(h, [h*v for v in y])))
        w = [s-d*v for s, v in zip(w, y)]
    for j, t in enumerate(w):
        if t:
            parts.append((t, inverse(0, [int(i==j) for i in range(5)])))
    return parts

def self_test():
    example = tuple(F(t,15) for t in [3,10,10,3,3])
    print("New separator on", example, "is", separate(example))
    assert test_cut(example, *separate(example))
    for x in example:
        d = 2 - sum(example)
        assert x > d and (x-d)**2 > x*(x+d)**2  # d < H(x)
    for p,q in product([F(1,10),F(2,3),F(1),F(7),F(123,7)], repeat=2):
        z = surface(p, q)
        h = 1/(3+sum(z))
        x = inverse(h,[h*t for t in z])
        assert all(w == 1/v-1 for v,w in zip(x,z))
        assert separate(x) is None
    accepted = excluded = 0
    for v in product(range(7), repeat=5):
        h = F(1, 3+sum(v))
        x = inverse(h, [h*t for t in v])
        cut = separate(x)
        if cut:
            assert test_cut(x, *cut)
            excluded += 1
        else:
            parts = decompose(x)
            assert all(t>0 for t, _ in parts) and sum(t for t, _ in parts)==1
            assert all(sum(t*y[i] for t,y in parts)==x[i] for i in range(5))
            for _, y in parts:
                assert all(y[i]==(1-y[i-2])*(1-y[i-3]) for i in range(5))
            accepted += 1
    print('Grid, decomposed',accepted,'separated',excluded)

if __name__ == '__main__':
    self_test()
