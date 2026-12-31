"""Exact integer log constraints and the 31-ray equality check of 050b."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'base-types'))
from profiles import rows


def system(frame, g):
    """frame[x][i] is (x dot b_i) / (b_i dot b_i), without unit scaling."""
    norm = frame[None]
    col = {}
    for x in g:
        supp = [i for i in range(3) if frame[x][i]]
        for i in supp[1:]:
            col[x, i] = len(col)
    data = []
    observed = {}
    for x, y in combinations(g, 2):
        if not g[x] & y:
            continue
        p = [norm[i]*frame[x][i]*frame[y][i] for i in range(3)]
        assert sum(p) == 0
        order = sorted((i for i in range(3) if p[i]), key=lambda i: abs(p[i]))
        if not order:
            continue
        big = order.pop()
        assert len(order) in (1, 2)
        if len(order) == 2:
            observed[x | y] = abs(p[order[0]]/p[big])
        for i in order:
            assert p[i]*p[big] < 0
            row = [0]*len(col)
            for z in (x, y):
                for j, sign in ((i, 1), (big, -1)):
                    if (z, j) in col:
                        row[col[z, j]] += sign
            data.append((row, abs(p[i]/p[big])))
    return len(col), data, observed


def reduce_rows(n, data):
    # Combine rows exactly. Retain the transformation on RHS values with
    # identical product ratios grouped into a single column.
    values = sorted({v for _, v in data if v != 1})
    pivots = {}
    contradictions = []
    for row, v in data:
        t = row + [int(v == u) for u in values]
        for j, p in pivots.items():
            if t[j]:
                t = [p[j]*a-t[j]*b for a, b in zip(t, p)]
                d = gcd(*t)
                if d > 1:
                    t = [u//d for u in t]
        j = next((i for i in range(n) if t[i]), None)
        if j is not None:
            pivots[j] = t
        elif sum(t[n:]):
            # True log relation failing at the uniform split.
            z = t[n:]
            assert Fraction(1) == product(u**c for u, c in zip(values, z))
            contradictions.append({u: c for u, c in zip(values, z) if c})
    return len(pivots), contradictions


def product(seq):
    p = 1
    for v in seq:
        p *= v
    return p


def check():
    source = HERE.parents[1]/'experiments/local-minimality/ck31.txt'
    d, *lines = source.read_text().splitlines()
    assert d == '2'
    rays = {}
    for i, line in enumerate(lines):
        a = list(map(int, line.split()))
        assert len(a) == 6 and not any(a[1::2])
        rays[1 << i] = tuple(a[::2])

    def dot(x, y):
        return sum(a*b for a, b in zip(rays[x], rays[y]))

    g = {x: sum(y for y in rays if not dot(x, y)) for x in rays}
    edges = [x | y for x, y in combinations(g, 2) if g[x] & y]
    bases = [x | y | z for x, y, z in combinations(g, 3) if g[x] & y and g[x] & g[y] & z]
    assert (len(g), len(edges), len(bases)) == (31, 71, 17)
    assert not any(rows(g, bases))
    for e in edges:
        h = g.copy()
        for x in g:
            if x & e:
                h[x] ^= e ^ x
        assert any(rows(h, [b for b in bases if b & e != e]))
    print('All 71 perpendicular pairs essential.')

    stats = Counter()
    shortest = None
    for base in bases:
        axes = [x for x in g if x & base]
        frame = {x: [Fraction(dot(x, b), dot(b, b)) for b in axes] for x in g}
        frame[None] = [dot(b, b) for b in axes]
        n, data, splits = system(frame, g)
        rank, obs = reduce_rows(n, data)
        assert rank == n
        bad = {e: u for e, u in splits.items() if u != Fraction(1, 2)}
        assert bool(bad) == bool(obs)
        for coeff in obs:
            size = sum(map(abs, coeff.values()))
            if shortest is None or size < shortest[0]:
                shortest = (size, [b.bit_length()-1 for b in axes], coeff)
        stats[n, len(splits), len(bad), len(set(bad.values()))] += 1
    print('columns, interior edges, unequal edges, distinct unequal splits, copies')
    for key in sorted(stats):
        print(*key, stats[key])
    print('Short obstruction', shortest)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
