"""057zzbq. Residual test after affine_selection.cpp with option 18."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

from affine_selection import unit_minor
from equal_seventeen import contains, graph, FORBID, TEN, START
from three_separation import selections

# Three additional impossible subgraphs and the exceptional single pair.
FAN = [(0,1,2), (0,3,4), (0,5,6), (1,7,8)]
A = graph(18, FAN + [(3,9,10), (7,11), (5,11), (8,9), (10,11),
                     (2,15), (9,15), (4,16), (7,16), (15,16,17), (6,17)])
B = graph(18, FAN + [(7,9,10), (8,11,12), (3,10), (4,11), (5,12),
                     (2,15), (9,15), (3,16), (8,16), (15,16,17), (6,17)])
C = graph(16, START + [(4,11), (5,11,12), (8,12), (3,13), (6,13),
                       (2,14), (13,14,15), (12,15)])
S = graph(18, START + [(2,11), (9,11,12), (4,13), (6,13), (11,13,14),
                       (1,15), (12,15), (3,16), (15,16,17), (8,17), (14,17)])
V = [(1,1,0), (1,-1,0), (0,0,1), (1,-1,1), (1,-1,-2), (1,1,1), (1,1,-2),
     (2,-1,0), (1,2,0), (1,0,-1), (1,2,1), (0,1,0), (1,0,1), (2,0,1),
     (1,0,-2), (1,1,-1), (0,1,1), (2,-1,1), (2,1,-1)]


def equalities(n, selected):
    return [(i, j) for i, j in combinations(range(n), 2)
            if all((s >> i ^ s >> j) & 1 == 0 for s in selected)]


def check_graph(g, t, d):
    n = len(g)
    assert n in (17, 18)
    selected = list(selections(g, 0))
    pairs = equalities(n, selected)

    def basis(triple):
        return all(g[i] >> j & 1 for i, j in combinations(triple, 2))

    # Two equalities occur across two bases sharing a ray,
    # except for the configuration S.
    if len(pairs) == 1:
        assert n == 18 and contains(g, S)
        assert sum(v.bit_count() for v in g) == sum(v.bit_count() for v in S)
    else:
        assert len(pairs) == 2 and len(set(sum(pairs, ()))) == 4, (pairs, g)
        (x, y), (a, b) = pairs
        assert any(basis((x, i, z)) and basis((y, j, z))
                   for i, j in [(a, b), (b, a)] for z in range(n))

    triples = list(combinations(range(n), 3))
    rows = [[int(i in b) for i in range(n)] for b in triples if basis(b)]
    assert len(rows) == t and d+t == n-1
    for a, b in pairs:
        assert unit_minor(rows + [[int(i == a)-int(i == b) for i in range(n)]])

    count = 0
    for triple in triples:
        if basis(triple):
            continue
        if all(sum(s >> i & 1 for i in triple) == 1 for s in selected):
            assert any(a in triple and b not in triple and
                       basis((set(triple)-{a}) | {b})
                       for x, y in pairs for a, b in [(x, y), (y, x)])
            for i, j in combinations(triple, 2):
                if len(pairs) == 2 and g[i] >> j & 1:
                    assert g[i] & g[j]
            count += 1
    return len(pairs), count


def example():
    def dot(i, j):
        return sum(a*b for a, b in zip(V[i], V[j]))

    for i, j in combinations(range(19), 2):
        assert dot(i, j)**2 < dot(i, i)*dot(j, j)
    for n in (18, 19):
        g = [sum(1 << j for j in range(n) if not dot(i, j)) for i in range(n)]
        selected = list(selections(g, 0))
        assert len(selected) == 22
        if n == 18:
            assert g == S and not g[3] & g[16]
            assert equalities(n, selected) == [(3,17)]
        else:
            assert g[18] == (1 << 3) | (1 << 16)
            assert equalities(n, selected) == [(3,17), (15,18)]
        for i, j in equalities(n, selected):
            assert 9*dot(i, j)**2 == 8*dot(i, i)*dot(j, j)

    data = Path(__file__).resolve().parents[2]/'experiments'/'local-minimality'
    ck = (data/'ck31.txt').read_text().splitlines()
    assert ck[0] == '2' and len(ck) == 32
    assert {tuple(t for a in v for t in (a, 0)) for v in V[:18]} <= {
        tuple(map(int, row.split())) for row in ck[1:]}


def verify(stream):
    counts, ext = Counter(), Counter()
    for line in stream:
        n, t, d, *g = map(int, line.split())
        assert len(g) == n
        if contains(g, FORBID) or contains(g, TEN):
            counts[n, t, 'old'] += 1
            continue
        if any(contains(g, h) for h in (A, B, C)):
            counts[n, t, 'new'] += 1
            continue
        pairs, extras = check_graph(g, t, d)
        counts[n, t, pairs] += 1
        if n == 17:
            for i, j in combinations(range(n), 2):
                if g[i] >> j & 1 and not g[i] & g[j]:
                    q = g+[(1 << i)+(1 << j)]
                    q[i] |= 1 << n
                    q[j] |= 1 << n
                    ext[t+1, check_graph(q, t+1, d)] += 1
    print(counts)
    print(ext)
    assert counts == {
        (16, 9, 'old'): 1, (17, 10, 'old'): 5, (17, 6, 2): 16,
        (17, 8, 2): 1, (18, 7, 2): 153, (18, 8, 2): 25,
        (18, 9, 2): 3, (18, 8, 1): 1, (18, 9, 'old'): 2,
        (18, 10, 'old'): 10, (18, 11, 'old'): 2, (18, 8, 'new'): 5}
    assert ext == {(7, (2, 3)): 128, (7, (2, 2)): 64,
                   (9, (2, 4)): 4, (9, (2, 5)): 4}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    example()
    verify(sys.stdin)
