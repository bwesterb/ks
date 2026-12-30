"""Verification for 030c. Supply the order-17 log(s) of classify.cpp."""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import sixteen

HERE = Path(__file__).resolve().parent
A = 17
ACTIVE = range(A)


def adjacent(g, x, y):
    return bool(g[x] >> y & 1)


def read(logs, size=A):
    counts = [0]*5
    graphs = []
    for path in logs:
        lines = Path(path).read_text().splitlines()
        assert lines.pop(0) == 'n bare nodes covers tests survivors'
        n, *row = map(int, lines.pop().split())
        assert n == size and len(row) == len(counts) and row[-1] == len(lines)
        counts = [x+y for x, y in zip(counts, row)]
        for line in lines:
            tag, n, k, *masks = line.split()
            assert tag == 'SURVIVOR' and int(n) == size == len(masks)
            graphs.append(sixteen.augment(list(map(int, masks)), int(k)))
    print('input counts', counts)
    return counts, graphs


def relabel(g, size=A):
    """Use degree refinement for grouping. The key is a full adjacency matrix."""
    I = range(len(g))
    neighbours = [[j for j in I if adjacent(g, i, j)] for i in I]
    # Keep actives, formal normals and the final state in separate cells.
    colour = [int(i >= size)+int(i == len(g)-1) for i in I]
    while True:
        t = [(colour[i], tuple(sorted(colour[j] for j in neighbours[i]))) for i in I]
        index = {x:i for i, x in enumerate(sorted(set(t)))}
        refined = [index[x] for x in t]
        if len(set(colour)) == len(index):
            break
        colour = refined
    order = sorted(I, key=colour.__getitem__)
    assert set(order[:size]) == set(range(size)) and order[-1] == len(g)-1
    return tuple(sum(1 << i for i, x in enumerate(order) if adjacent(g, x, y))
                 for y in order)


def old_extensions():
    """Add vertex 16 to the sole active graph of 030."""
    old = sixteen.target()
    for partner in [None, *range(10, 16)]:
        def new(x):
            if x < 16:
                return x
            return x+1+int(x == sixteen.V and partner is not None)

        g = [0]*(new(sixteen.V)+1)
        for i, j in combinations(range(len(old)), 2):
            if adjacent(old, i, j):
                sixteen.join(g, new(i), new(j))
        if partner is None:
            for x in sixteen.SPARE:
                sixteen.join(g, x, 16)
        else:
            sixteen.join(g, 16, partner)
            for x in (16, partner, len(g)-1):
                sixteen.join(g, 22, x)
        yield g


class Extension:
    """Find one choice valid for all possible placements of a graph."""
    def __init__(self, g, exe, size=A):
        self.active = range(size)
        self.g = g
        self.v = len(g)-1
        self.exe = exe
        self.triples = [t for t in combinations(self.active, 3)
                        if all(adjacent(g, x, y) for x, y in combinations(t, 2))]
        self.h = {}
        self.matched = set()
        for h in range(size, self.v):
            p = tuple(x for x in self.active if adjacent(g, h, x))
            assert len(p) == 2 and adjacent(g, *p) and adjacent(g, self.v, h)
            assert self.matched.isdisjoint(p)
            self.matched.update(p)
            self.h[p] = h
            for x in p:
                self.h[x,] = h
        self.known = [p for p in self.h if len(p) == 2]
        self.proved = set()

    def query(self, a, b=None):
        """Force a perpendicularity. A tuple denotes a horizontal normal."""
        g = self.g.copy()

        def label(p):
            if isinstance(p, int):
                return p
            if p in self.h:
                return self.h[p]
            h = len(g)
            g.append(0)
            sixteen.join(g, self.v, h)
            for x in p:
                sixteen.join(g, x, h)
            if len(p) == 2:
                sixteen.join(g, *p)
            return h

        x = label(a)
        if b is not None:
            sixteen.join(g, x, label(b))
        return g

    def test(self, queries, depth):
        left = sixteen.survivors(self.exe, list(queries.values()), depth)
        masks = {tuple(g) for g in left}
        return {key for key, g in queries.items() if tuple(g) in masks}

    def possible_pairs(self, depth):
        # A span-v pair forms no active triangle. The pairs are a matching.
        free = [x for x in self.active if x not in self.matched]
        candidates = {p:self.query(p) for p in combinations(free, 2)
                      if not any(set(p) <= set(t) for t in self.triples)}
        return self.known + sorted(self.test(candidates, depth))

    def choices(self, chosen=frozenset()):
        # Only a witness is needed. Try minimal transversal candidates first.
        for t in self.triples:
            if chosen.isdisjoint(t):
                for x in t:
                    if all(not adjacent(self.g, x, y) for y in chosen):
                        yield from self.choices(chosen | {x})
                return
        yield chosen

    @staticmethod
    def conflicts(s, pairs):
        ones = [p for p in pairs if s.isdisjoint(p)]
        for x, y in combinations(sorted(s), 2):
            yield x, y             # selected active rays
            yield (x,), (y,)       # forced zeros in a horizontal pair
        for x in sorted(s):
            for p in ones:
                yield x, p         # selected active and a forced one
        for p, q in combinations(ones, 2):
            if not set(p).intersection(q):
                yield p, q         # forced ones in a horizontal pair

    def witness(self, depth):
        pairs = self.possible_pairs(depth)
        failed = set()
        for s in self.choices():
            rules = set(self.conflicts(s, pairs))
            if not failed.isdisjoint(rules):
                continue
            queries = {k:self.query(*k) for k in rules - self.proved}
            left = self.test(queries, depth)
            self.proved.update(queries.keys() - left)
            failed.update(left)
            if not left:
                assert all(len(s.intersection(t)) == 1 for t in self.triples)
                assert rules <= self.proved
                return sorted(s)
        return None


def verify(exe, graphs):
    counts = Counter()
    for i, g in enumerate(graphs):
        checker = Extension(g, exe)
        for depth in (1, 8, 34):
            s = checker.witness(depth)
            if s is not None:
                counts[depth] += 1
                print('case', i, 'depth', depth, 'chosen', *s)
                break
        else:
            raise RuntimeError(f'unresolved {g}')
    print('extension totals by depth', sorted(counts.items()))


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    counts, graphs = read(sys.argv[1:])
    assert counts == [776579, 1477789357, 133530797, 28323801, 16765]
    # Keep one original labelling per key.
    unique = {}
    for g in graphs:
        unique.setdefault(relabel(g), g)
    print('grouped inputs', len(unique))
    assert len(unique) == 1386
    with tempfile.TemporaryDirectory() as t:
        exe = Path(t)/'filter'
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++17',
                        HERE/'filter.cpp', '-o', exe], check=True)
        print('one more active ray in 030')
        verify(exe, list(old_extensions()))
        left = sixteen.survivors(exe, list(unique.values()), 34)
        print('remaining', len(left), 'by pair count',
              sorted(Counter(len(g)-A-1 for g in left).items()))
        assert Counter(len(g)-A-1 for g in left) == {3:2, 4:2, 5:28, 6:24, 7:1}
        verify(exe, left)


if __name__ == '__main__':
    main()
