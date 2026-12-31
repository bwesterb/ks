"""Count induced odd holes on zero rays, one ray deleted. See 060e."""
from pathlib import Path
import sys
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/'base-types'), str(ROOT/'odd-holes')]
import cubic
from count import holes
from profiles import graph, rows


def summary(name):
    g, bases, _ = cubic.system() if name == 'cubic39' else graph(name)
    h = [{j for j in range(len(g)) if g[1<<i] & (1<<j)} for i in range(len(g))]
    O = [sum(1<<j for j in a) for a in holes(h)]
    assert len(set(O)) == len(O)
    U = sum(g)
    result = {}
    assert not any(rows(g, bases))
    for v in g:
        t = [b for b in bases if not v & b]
        r = len(bases) - len(t)
        L = result.setdefault(r, [])
        S = list(rows(g, t, U, banned=v))
        assert len(set(S)) == len(S) > 0
        for s in S:
            assert any(v & b and not b & s for b in bases)
            assert s & g[v]
            C = [a for a in O if not a & (s|v)]
            assert C or r >= 3
            k = min((a.bit_count() for a in C), default=0)
            L.append((len(C), k))
    return {r: (len(L), min(x for x, _ in L), max(x for x, _ in L),
                dict(Counter(y for _, y in L))) for r, L in result.items()}


if __name__ == '__main__':
    expected = {
        'ck31': {1: (52, 2, 20, {7: 40, 5: 12}),
                 2: (124, 2, 27, {5: 60, 7: 56, 11: 8}),
                 3: (60, 0, 6, {0: 24, 7: 20, 5: 12, 9: 4}),
                 4: (114, 0, 21, {7: 44, 9: 30, 0: 20, 5: 16, 11: 4})},
        'peres33': {1: (384, 4, 6, {7: 384}),
                    2: (96, 2, 6, {7: 96}),
                    4: (456, 0, 6, {7: 192, 5: 144, 0: 120})},
        'cubic39': {1: (2676, 3, 26, {5: 2022, 7: 654}),
                    4: (3234, 0, 29, {5: 2172, 7: 657, 0: 177, 9: 171, 11: 57})}}
    for name, table in expected.items():
        result = summary(name)
        print(name, result)
        assert result == table
