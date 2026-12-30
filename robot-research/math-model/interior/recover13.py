"""Identify the eleven remaining rows of 047c over Q(sqrt(2))."""
from collections import Counter
from itertools import combinations
from math import gcd

import completion as co

# Signed entries use the same encoding as completion.py. Here 3 denotes 2.
INTERIOR34 = {
    (1, 1, -3), (1, -3, 1), (1, -3, -1), (1, 1, 3),
    (1, -1, 1), (1, 3, -1), (1, -1, -1), (1, 1, -1),
    (3, -1, 1), (1, -1, -3), (3, 1, -1), (1, 1, 1), (3, 1, 1),
}


def drop(record, d):
    _, octants, *fields = record.split()
    assert len(octants) == 13 and len(fields) == 4

    def restrict(bits):
        z, index, m = 0, 0, int(bits)
        for j in range(13):
            for i in range(j):
                if i != d and j != d:
                    z |= (m & 1) << index
                    index += 1
                m >>= 1
        assert m == 0 and index == 66
        return str(z)

    # completion.recover uses only the order from the first field.
    return ' '.join(['K', octants[:d]+octants[d+1:]] + list(map(restrict, fields)))


def identify(record):
    for d in range(13):
        try:
            u = co.recover(drop(record, d))
        except (AssertionError, ZeroDivisionError, IndexError):
            continue  # These twelve rays did not give a rank certificate.
        for name in ('ck31', 'peres33'):
            if co.complete(u) in set(co.copies(co.example(name))):
                return name
    # In the other records ALL 13 interiors are determined.
    assert co.recover(record) == INTERIOR34
    full = co.complete(INTERIOR34)
    assert len(full) == 34 and not co.colourable(full)
    assert all(co.colourable(full-{x}) for x in full)
    return 'full34'


# The extra interior can have more general coordinates. A field element is
# a pair (a,b) encoding a+b*sqrt(2). Divide out the first nonzero entry
# by multiplying by its conjugate, removing the gcd and fixing the sign.
def normal(x):
    a, b = next(t for t in x if any(t))
    y = [(a*i-2*b*j, a*j-b*i) for i, j in x]
    d = gcd(*(u for t in y for u in t))
    assert d
    if a*a < 2*b*b:
        d = -d
    return tuple((i//d, j//d) for i, j in y)


def decode(x):
    table = [(0, 0), (1, 0), (0, 1), (2, 0)]
    return normal([tuple(q if i > 0 else -q for q in table[abs(i)]) for i in x])


def perpendicular(x, y):
    return (sum(a*c+2*b*d for (a, b), (c, d) in zip(x, y)) == 0 and
            sum(a*d+b*c for (a, b), (c, d) in zip(x, y)) == 0)


def cross(x, y):
    def prod(i, j):
        a, b = x[i]
        c, d = y[j]
        return a*c+2*b*d, a*d+b*c
    return normal([tuple(a-b for a, b in zip(prod(i-2, i-1), prod(i-1, i-2)))
                   for i in range(3)])


AXES = {decode(x) for x in ((1, 0, 0), (0, 1, 0), (0, 0, 1))}


def complete(r):
    normals = {cross(x, a) for x in r for a in AXES}
    projections = {cross(cross(x, a), a) for x in r for a in AXES}
    return r | AXES | normals | projections


def extensions():
    for name, count in (('ck31', 20), ('peres33', 24)):
        original = {decode(x) for x in co.example(name)}
        r = {x for x in original if all(map(any, x))}
        assert len(r) == 12 and complete(r) == original
        # The third ray of an old interior pair is always on a plane.
        for x, y in combinations(r, 2):
            if perpendicular(x, y):
                assert not all(map(any, cross(x, y)))
        other = {cross(x, cross(x, a)) for x in r for a in AXES} - r
        assert len(other) == count
        sizes = Counter()
        for v in other:
            g = complete(r | {v})
            sizes[len(g)] += 1
            assert all(co.colourable(g-{w}, perpendicular) for w in original-r)
        print(name, 'additional rays', len(other), 'completion sizes', sizes)
