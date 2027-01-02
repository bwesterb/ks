"""Short finite tests for 112. Python 3, no dependencies outside this repository."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'fields'))
import critical_fifteen as cubic


def graph(V):
    return [sum(1 << j for j, y in enumerate(V) if not dot(x, y)) for x in V]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))


def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m -= u


def triangles(G):
    return [(1 << i) | (1 << j) | (1 << k)
            for i, j, k in combinations(range(len(G)), 3)
            if (G[i] >> j) & (G[i] >> k) & (G[j] >> k) & 1]


def independent(G):
    def extend(s, remaining):
        yield s
        while remaining:
            v = remaining & -remaining
            remaining -= v
            yield from extend(s | v, remaining & ~G[v.bit_length()-1])
    return extend(0, (1 << len(G))-1)


def choices(G, misses):
    B = triangles(G)
    return [s for s in independent(G) if sum(not b & s for b in B) <= misses]


def maximum(L):
    n = max(s.bit_count() for s in L)
    return n, [s for s in L if s.bit_count() == n]


def marked(G, L, r):
    # Repeated marks are positions in a list and count separately.
    return {p for p in combinations_with_replacement(range(len(G)), r)
            if all(sum(s >> i & 1 for i in p) <= 1 for s in L)}


def yu():
    Y = [x for x in product((1, 0, -1), repeat=3) if x > (0, 0, 0)]
    G = graph(Y)
    T = triangles(G)
    assert len(T) == 4
    bodies = [i for i, x in enumerate(Y) if all(x)]
    assert len(bodies) == 4
    n, L = maximum(choices(G, 0))
    m, J = maximum(choices(G, 1))
    assert n == m == 4 and len(L) == 12 and len(J) == 28
    assert all(sum(s >> i & 1 for i in bodies) == 1 for s in L)

    # Exterior contacts. Two old neighbours force the exterior position.
    terminals = {}
    for x, y in combinations(Y, 2):
        v = cross(x, y)
        if all(any(cross(v, z)) for z in Y):
            mask = sum(1 << i for i, z in enumerate(Y) if not dot(v, z))
            assert mask.bit_count() == 2
            i, j = bits(mask)
            assert G[i] >> j & 1
            terminals[mask] = v
    assert len(terminals) == 12
    assert all(dot(v, w) for v, w in combinations(terminals.values(), 2))
    small = [0]+[1 << i for i in range(13)]
    allowed = small+list(terminals)
    assert all(any(not s & (x | y) for s in L) for x, y in
               combinations_with_replacement(allowed, 2))
    assert all(any(s >> i & 1 and not s & x for s in L)
               for x in allowed for i in range(13) if not x >> i & 1)
    assert all(any(s & t and not s & (x | y) for s in L)
               for t in terminals for x, y in combinations_with_replacement(small, 2)
               if not t & (x | y))
    assert all(any(s >> i & s >> j & 1 for s in L) ==
               (not (G[i] >> j & 1) and not (i in bodies and j in bodies and i != j))
               for i, j in combinations_with_replacement(range(13), 2))

    bases = {tuple(bits(t)) for t in T}
    double = {tuple(sorted((i, j, k))) for i, j in combinations(bodies, 2)
              for k in bits(G[i] & G[j])}
    assert len(double) == 6
    assert marked(G, L, 3) == bases | set(combinations(bodies, 3)) | double
    assert marked(G, J, 3) == bases
    assert marked(G, L, 4) == {tuple(bodies)}
    assert not marked(G, J, 4) and not marked(G, L, 5)
    print("Yu-Oh", len(L), len(J), len(allowed), len(terminals))


def unbased(G):
    # All contact masks for a new ray in no basis. Two old neighbours
    # cannot be adjacent or have any common neighbour.
    incompatible = [a | sum(1 << j for j, b in enumerate(G) if a & b)
                    for a in G]
    return list(independent(incompatible))


def extend(G, pair):
    n = len(G)
    return [a | ((pair >> j & 1) << n) for j, a in enumerate(G)]+[pair]


REAL = [1, 3, 5, 6, 7, 9, 12, 13, 14, 15, 16, 18, 20, 23, 25, 26, 27, 28,
        31, 32, 33, 34, 36, 37]  # 049zzh, zero based


def sixteen():
    G = cubic.check()
    n, L = maximum(choices(G, 0))
    m, J = maximum(choices(G, 1))
    assert n == m == 5 and len(L) == 18 and len(J) == 42
    assert all(any(s >> i & 1 for s in L) for i in range(15))

    def blocked(family):
        return [(i, j) for i, j in combinations(range(15), 2)
                if all(s & ((1 << i) | (1 << j)) for s in family)]

    assert blocked(L) == [(0, 2)] and blocked(J) == []
    assert not G[0] & G[2] and not G[0] >> 2 & 1
    extra = extend(G, 5)
    text = (ROOT/'fields/critical_sixteen.txt').read_text().splitlines()
    assert len(text) == 38
    failed = []
    for i in REAL:
        n, *H = map(int, text[i].split())
        assert len(H) == n == 16
        if maximum(choices(H, 0))[0] < 6:
            failed.append(i)
    assert failed == [1, 5, 18, 23, 25, 32, 33]
    print("sixteen", failed)
    for i in failed+[None]:
        H = extra if i is None else list(map(int, text[i].split()[1:]))
        n, L = maximum(choices(H, 0))
        assert n == 5 and maximum(choices(H, 1))[0] >= 6
        marks = unbased(H)
        assert all(any(not s & m for s in L) for m in marks)
        assert all(any(s >> j & 1 for s in L) for j in range(16))
        print("extra", i, len(L), len(marks))


def covered():
    Y = [x for x in product((1, 0, -1), repeat=3) if x > (0, 0, 0)]
    bodies = [x for x in Y if all(x)]
    profiles = Counter()
    for word in product(range(3), repeat=4):
        extra = [tuple(-2*a if j == i else a for j, a in enumerate(x))
                 for x, i in zip(bodies, word)]
        profiles[maximum(choices(graph(Y+extra), 0))[0]] += 1
    assert min(profiles) >= 6
    print("seventeen", profiles)
    text = (ROOT/'three-colours/colourings18.txt').read_text().splitlines()
    assert len(text) == 77
    profiles = Counter()
    for line in text:
        G = list(map(int, line.split('|')[0].split()))
        assert len(G) == 18
        profiles[maximum(choices(G, 0))[0]] += 1
    assert profiles == {7: 58, 8: 19}
    print("eighteen", profiles)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    yu()
    sixteen()
    covered()
