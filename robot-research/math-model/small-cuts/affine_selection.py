"""Classify the graphs left by affine_selection.cpp."""
from collections import Counter
from itertools import combinations
import sys

from equal_seventeen import contains, FORBID, TEN
from three_separation import selections


def unit_minor(rows):
    columns = range(len(rows[0]))
    pivots = []
    for row in rows:
        for i, pivot in pivots:
            row = [a-row[i]*b for a, b in zip(row, pivot)]
        i = next((i for i in columns if abs(row[i]) == 1), None)
        if i is None:
            return False
        pivots.append((i, [row[i]*a for a in row]))
    return True


def check():
    counts = Counter()
    for line in sys.stdin:
        n, t, d, *g = map(int, line.split())
        assert len(g) == n
        if contains(g, FORBID) or contains(g, TEN):
            counts[n, t, 'excluded'] += 1
            continue
        assert n == 17 and d+t == n-1
        selected = list(selections(g, 0))
        pairs = [(i, j) for i, j in combinations(range(n), 2)
                 if all((s >> i ^ s >> j) & 1 == 0 for s in selected)]
        assert len(pairs) == 2 and len(set(sum(pairs, ()))) == 4

        def basis(triple):
            return all(g[i] >> j & 1 for i, j in combinations(triple, 2))

        triples = list(combinations(range(n), 3))
        rows = [[int(i in b) for i in range(n)] for b in triples if basis(b)]
        assert len(rows) == t
        for a, b in pairs:
            assert unit_minor(rows + [[int(i == a)-int(i == b) for i in range(n)]])

        # Every nongeometric exact-one triple is obtained from a
        # basis by a single substitution of equal bits.
        extra = 0
        for triple in triples:
            if basis(triple):
                continue
            if all(sum(s >> i & 1 for i in triple) == 1 for s in selected):
                assert any(a in triple and b not in triple and
                           basis((set(triple)-{a}) | {b})
                           for x, y in pairs for a, b in [(x, y), (y, x)])
                for i, j in combinations(triple, 2):
                    if g[i] >> j & 1:
                        assert g[i] & g[j]
                extra += 1
        counts[n, t, extra] += 1

    print(counts)
    assert counts == {(16, 9, 'excluded'): 1, (17, 10, 'excluded'): 5,
                      (17, 6, 2): 16, (17, 8, 4): 1}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
