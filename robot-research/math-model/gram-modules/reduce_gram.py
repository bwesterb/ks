"""Exact denominator patterns and verification of elimination in 070."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'valuations'))
from pivots import read, dot, order


def examples():
    for d, name in enumerate(('ck31', 'peres33', 'cubic39'), 1):
        v = read(name, d)
        n = len(v)
        q = [[order(dot(a, b)) for a in v] for b in v]
        val = [[2*q[i][j]-q[i][i]-q[j][j] for j in range(n)] for i in range(n)]
        yield name, val


def patterns(val):
    X = set(range(len(val)))
    edge = {i: {j for j in X if val[i][j] == float('inf')} for i in X}
    B = {frozenset(t) for t in combinations(X, 3)
         if all(j in edge[i] for i, j in combinations(t, 2))}
    minimum = min(map(min, val))
    assert minimum < 0
    z = {i for i in X if min(val[i]) > minimum}
    u = X-z
    parts = {frozenset(j for j in u if val[i][j] > minimum) for i in u}
    assert len(parts) in (2, 3)
    assert sum(map(len, parts)) == len(u) and set.union(set(), *parts) == u
    assert all((val[i][j] == minimum) == (not any({i,j} <= p for p in parts))
               for i, j in combinations(u, 2))
    exceptional = {i for i in X if any(val[j][k] < 0 for j, k in combinations(edge[i], 2))}
    assert exceptional <= z
    assert all(len(b & u) in (0, 2) for b in B)
    assert any(b <= z for b in B)
    return edge, B, z, parts, exceptional


def components(val, edge, z):
    left = set(edge)-z
    while left:
        start = min(left)
        colours = {start: 0}
        todo = [start]
        while todo:
            i = todo.pop()
            for j in edge[i]-z:
                if j not in colours:
                    colours[j] = 1-colours[i]
                    todo.append(j)
                assert colours[i] != colours[j]
        W = set(colours)
        left -= W
        boundary = z & set().union(*(edge[i] for i in W))
        assert all(val[i][j] == 0 for i, j in combinations(boundary, 2))
        yield colours, boundary


def subsets(W):
    for size in range(len(W)+1):
        for v in combinations(W, size):
            yield frozenset(v)


def clauses(edge, z, colours):
    # Store a negative and a positive set of literals per clause.
    W = set(colours)
    raw = set()

    def visit(neg, pos, i, seen):
        if colours[i] == 0:
            for j in (edge[i] & z)-pos:
                raw.add((neg | frozenset([j]), pos))
        for j in (edge[i] & W)-seen:
            extra = frozenset()
            if colours[i] == 1:
                extra = frozenset(edge[i] & edge[j] & z)
                if not extra or extra & neg:
                    continue
                assert len(extra) == 1
            visit(neg, pos | extra, j, seen | {j})

    for i in W:
        if colours[i] == 1:
            for t in edge[i] & z:
                visit(frozenset([t]), frozenset(), i, {i})
    return {(a, b) for a, b in raw
            if not any((c < a and d <= b) or (c <= a and d < b) for c, d in raw)}


def passes(cs, chosen):
    return not any(a <= chosen and not b & chosen for a, b in cs)


def test_component(edge, B, z, colours, boundary):
    W = set(colours)
    cs = clauses(edge, z, colours)
    # Check every boundary assignment by direct enumeration of the piece.
    possible = [s for s in subsets(W) if not any(edge[x] & s for x in s)]
    triples = [b for b in B if b & W]
    for t in subsets(boundary):
        ok = any(not any(edge[x] & t for x in s) and
                 all(len(b & (s | t)) == 1 for b in triples) for s in possible)
        assert passes(cs, t) == ok
    return cs


def assignments(edge, B, available, chosen):
    if any(not (b & (chosen | available)) for b in B):
        return
    if not available:
        yield chosen
        return
    i = max(available, key=lambda x: len(edge[x] & available))
    yield from assignments(edge, B, available-{i}, chosen)
    yield from assignments(edge, B, (available-{i})-edge[i], chosen | {i})


def report(name, val):
    edge, B, z, parts, exceptional = patterns(val)
    pieces = list(components(val, edge, z))
    restrictions = [test_component(edge, B, z, w, h) for w, h in pieces]
    core = [b for b in B if b <= z]
    fails = Counter(sum(not passes(cs, s) for cs in restrictions)
                    for s in assignments(edge, core, z, set()))
    assert not fails[0]
    print(name, 'D', -min(map(min, val)), 'Z', len(z), 'pivots', len(exceptional),
          'core bases', len(core), 'parts', sorted(map(len, parts)))
    print('pieces (size, boundary, clauses)',
          [(len(w), len(h), len(cs)) for (w, h), cs in zip(pieces, restrictions)])
    print('core colourings', sum(fails.values()), 'failing pieces', sorted(fails.items()))


if __name__ == '__main__':
    for name, val in examples():
        report(name, val)
