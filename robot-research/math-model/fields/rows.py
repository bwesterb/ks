"""One-row test from 049e on exact Conway–Kochen and Peres input."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'interior'))
from completion import example


def dot(x, y):
    # The integer pair encodes a + b sqrt(2).
    d = [0, 0]
    for i, j in zip(x, y):
        if i*j:
            k, t = divmod(abs(i)+abs(j)-2, 2)
            d[t] += (1 if i*j > 0 else -1) << k
    return tuple(d)


def cosine(x, y):
    a, b = dot(x, y)
    den = dot(x, x)[0]*dot(y, y)[0]
    return Fraction(a*a+2*b*b, den), Fraction(2*a*b, den)


def check(name):
    rays = example(name)
    adj = {x: {y for y in rays if dot(x, y) == (0, 0)} for x in rays}
    counts = Counter()
    for v in rays:
        active = rays - {v} - adj[v]
        seen = {min(active)}
        while True:
            new = seen.union(*(adj[x] & active for x in seen))
            if seen == new:
                break
            seen = new
        assert seen == active
        if any(cosine(v, x)[1] for x in active):
            counts['quadratic'] += 1
            continue
        g = {x: cosine(v, x)[0] for x in active}
        d = [(1-g[x]-g[y])/(g[x]*g[y]) for x, y in combinations(active, 2)
             if y in adj[x] and g[x]+g[y] != 1]
        assert min(d) > 0
        nontrivial = False
        for t in d:
            z = t*d[0]
            m = z.numerator*z.denominator
            if isqrt(m)**2 != m:
                assert isqrt(2*m)**2 == 2*m
                nontrivial = True
        assert nontrivial == (name == 'peres33')
        counts['rational'] += 1
    print(name, dict(counts))


if __name__ == '__main__':
    check('ck31')
    check('peres33')
