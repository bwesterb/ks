"""Finite cell calculations for 110c and the cuts at seven."""
from collections import Counter
from itertools import combinations
from math import isqrt
from cells import G, Cell, dot, ids, mask, bit, subsets


def det(x, y):
    return dot(x, x) * dot(y, y) - dot(x, y) ** 2


def cross(x, y):
    return tuple(x[i-2] * y[i-1] - x[i-1] * y[i-2] for i in range(3))


def overlaps(p):
    # For p >= 7, reductions of distinct G rays are linearly independent.
    # An isotropic normal orthogonal to both must be their cross product mod p.
    for x, y in combinations(sorted(G), 2):
        if det(x, y) % p == 0:
            w = cross(x, y)
            assert any(a % p for a in w)
            yield frozenset(z for z in G if not dot(w, z) % p)


def check_separation(g, C, H):
    # Join outside rays sharing any one of the bases of C.
    outside = C & ~H
    parts = []
    remaining = outside
    while remaining:
        X = remaining & -remaining
        while True:
            old = X
            for t in g.T:
                if t & X and t & C == t:
                    X |= t & outside
            if old == X:
                break
        remaining ^= X
        parts.append(X)
    for m in subsets(bit(len(parts)) - 1):
        X = sum(parts[i] for i in ids(m))
        Y = outside ^ X
        if X and Y:
            assert not (g.eligible(X, C & ~Y) and g.eligible(Y, C & ~X))
    return tuple(sorted(x.bit_count() for x in parts))


def run():
    g = Cell(3)
    g.single()
    C = next(iter(g.copies()))
    primes = [p for p in range(7, 37) if all(p % i for i in range(2, isqrt(p) + 1))]
    values = {det(x, y) for x, y in combinations(G, 2)}
    large = sorted(d for d in values if any(d % p == 0 for p in primes if p >= 11))
    print("determinants with prime >= 11", large)
    assert large == [11, 29]
    single = [0] + [bit(i) for i in range(37)]
    print("at most one", sorted(Counter(check_separation(g, C, h) for h in single).items()))
    for p in (7, 11, 29):
        Hs = set(overlaps(p))
        counts = Counter()
        for H in Hs:
            assert all(dot(x, y) for x, y in combinations(H, 2))
            M = mask(g.V.index(x) for x in H)
            counts[len(H), check_separation(g, C, M)] += 1
        print(p, sorted(counts.items()))


if __name__ == "__main__":
    run()
