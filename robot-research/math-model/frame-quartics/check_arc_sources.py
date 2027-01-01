"""Exact projection certificates and pattern verification in 101za and 101zb."""
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import sys

assert __debug__
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "zero-arcs"))
import five
import five_patterns as fp

SCALE = 10**9
CODES = {"-": (0, 4), "A": (0, 2), "B": (2, 4), "a": (0, 1),
         "b": (1, 2), "c": (2, 3), "d": (3, 4)}


def verify(H, extra, word, mode, weights):
    """027g projection equations with the parameter intervals encoded by word."""
    n = fp.vertices(H)
    pairs = [t for t in H if len(t) == 2]
    assert len(pairs) == len(word)
    assert mode in (2, 3)
    edges = fp.edges(H)+list(extra)
    full = [t for t in combinations(range(n), 3)
            if set(combinations(t, 2)) <= set(edges)]

    def Q(a, i):
        return a*(n+1)+i

    def V(a):
        return Q(a, n)

    eq = []
    for a in range(mode):
        for t in full:
            eq.append((V(a), [Q(a, j) for j in t]))
    if mode == 3:
        eq.extend([(V(2), [Q(0, 0)]), (Q(2, 0), [V(2)])])
        for i, j in edges:
            if 0 in (i, j):
                eq.append((Q(2, i+j), []))
    forms, d = five.eliminate(mode*(n+1), eq)
    matrix = [[0]*d for _ in range(d)]

    def add(u, v, w):
        if w:
            for i, r in forms[u]:
                for j, s in forms[v]:
                    matrix[i][j] += w*r*s
                    matrix[j][i] += w*r*s

    # All products are scaled by 16*10^9, clearing both quarter denominators.
    bound = 16*6445*SCALE//10000
    add(V(0), V(0), bound)
    add(V(1), V(1), bound)
    add(V(0), V(1), -32*SCALE)
    for (i, j), code in zip(pairs, word):
        lo, hi = CODES[code]
        w = next(weights)
        assert w >= 0
        for a, l in enumerate((4-lo, lo)):
            for b, r in enumerate((4-hi, hi)):
                for u, x in [(V(a), 1), (Q(a, i), -1), (Q(a, j), -1)]:
                    for v, y in [(V(b), 1), (Q(b, i), -1), (Q(b, j), -1)]:
                        add(u, v, w*l*r*x*y)
    for a in range(mode):
        for b in range(mode):
            for j in range(n):
                w = 16*next(weights)
                add(Q(a, j), Q(b, j), w)
                add(V(a), Q(b, j), -w)
            for i, j in edges:
                add(Q(a, i), Q(b, j), 16*next(weights))
    w = 16*next(weights)
    add(V(0), V(0), w)
    add(V(1), V(1), -w)
    assert next(weights, None) is None
    five.positive_definite(matrix)


def cover(H, extra, words):
    pairs = [t for t in H if len(t) == 2]
    k = len(pairs)
    left = set(product(range(4), repeat=k))
    for perm in fp.automorphisms(H):
        if fp.relabel(extra, perm) != extra:
            continue
        image = [pairs.index(tuple(sorted(perm[i] for i in t))) for t in pairs]
        for word in words:
            for cell in product(*(range(*CODES[word[j]]) for j in image)):
                left.discard(cell)
                left.discard(tuple(3-i for i in cell))
    assert not left


def light_vertices(H, extra):
    """Two distinct contexts reduced by the same blocker to perpendicular choices."""
    pairs = [t for t in H if len(t) == 2]
    edges = set(fp.edges(H)) | set(extra)
    light = set()
    for x in range(fp.vertices(H)):
        for t, u in combinations(pairs, 2):
            if x in t or x in u:
                continue
            for i, j in product(t, u):
                needed = [(x, sum(t)-i), (x, sum(u)-j), (i, j)]
                if all(tuple(sorted(e)) in edges for e in needed):
                    light.add(x)
    return light


def main():
    certs = defaultdict(list)
    for line in (HERE / "arc_sources.txt").read_text().splitlines():
        key, code, mode, *weights = line.split()
        certs[int(key)].append((code, int(mode), map(int, weights)))
    assert set(certs) == {6, 7, 8, 9, 10, 16, 17, 18, 19, 22, 23}
    pairs = tuple((i, i+1) for i in range(0, 10, 2))
    four = pairs[:4]+((8, 9, 10),)
    common = {(0, 2), (0, 4), (1, 6), (2, 7), (3, 5)}
    geometry = {
        11: (pairs, common | {(1, 8), (3, 9)}),
        12: (pairs, common | {(1, 8), (4, 9)}),
        15: (pairs, common | {(4, 8), (7, 9)}),
        20: (four, common | {(1, 8), (3, 9), (4, 10)}),
        21: (four, common | {(1, 8), (4, 9), (7, 10)}),
        13: (pairs, common - {(3, 5)} | {(1, 8), (3, 9), (5, 8)}),
    }
    counts = [0]*5
    for i, (H, extra) in enumerate(fp.patterns()):
        light = light_vertices(H, extra)
        if i in geometry:
            assert geometry.pop(i) == (H, set(extra))
            assert ({2, 8} if i == 13 else {0, 2}) <= light
            counts[0] += 1
        elif i in certs:
            rows = certs.pop(i)
            for code, mode, weights in rows:
                verify(H, extra, code, mode, weights)
                counts[mode+1] += 1
            cover(H, extra, [c for c, _, _ in rows])
            counts[1] += 1
        else:
            assert any(len(t) == 2 and set(t) <= light for t in H)
            counts[2] += 1
    assert not geometry and not certs
    assert counts == [6, 11, 7, 41, 5]
    print("geometric cases", counts[0], "projection cases", counts[1],
          "two light ends", counts[2])
    print("two-vector and three-vector forms", counts[3], counts[4])


if __name__ == "__main__":
    main()
