"""Small active sides and the two pointed configurations used in 051b."""
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'active-extension'))
sys.path.insert(0, str(ROOT / 'active-rays'))
import example as ex
import sixteen


def triangles(a):
    return [{x, y, z} for x in range(len(a)) for y in a[x] if x < y
            for z in a[x] & a[y] if y < z]


def check_fifteen():
    rays = json.loads(ex.SOURCE.read_text())['rays']
    h = ex.edges(rays)[19]
    assert h == {8, 10, 15, 18}
    assert all(len(ex.edges(rays)[i]) == 3 for i in h)
    active = set(range(19)) - h
    assert all(ex.dot(rays[x], rays[y]) != ex.ZERO for x,y in combinations(h, 2))
    normals = {x: ex.normal(rays[x], rays[19]) for x in active}
    assert all(ex.dot(normals[x], normals[y]) != ex.ZERO
               for x,y in combinations(active, 2))
    same = {frozenset((x,y)) for x,y in combinations(active, 2)
            if not ex.nonzero(ex.normal(normals[x], normals[y]))}
    assert same == {frozenset(ex.edges(rays)[i] - {19}) for i in h}
    extra = ex.normal(rays[3], rays[17])
    for extended in (False, True):
        data = rays + ([extra] if extended else [])
        adj = ex.edges(data)
        if extended:
            assert adj[20] == {3, 6, 17}
        for i in h:
            mate = ex.normal(rays[i], rays[19])
            assert all(ex.dot(mate, data[j]) != ex.ZERO
                       for j in range(len(data)) if j not in h | {19})
        bases = triangles(adj)

        def colourings(chosen):
            for t in bases:
                if not chosen & t:
                    for x in t - h - {19}:
                        if not chosen & adj[x]:
                            yield from colourings(chosen | {x})
                    return
            yield chosen

        def choices(s):
            assert all(not adj[x] & s for x in s)
            return list(colourings(s))

        assert all(choices({x}) for x in h)
        if not extended:
            for x in h:
                c = choices({x})
                if x != 18:
                    assert set.intersection(*c) == {x}
            for p in combinations(h, 2):
                if set(p) != {10, 15}:
                    assert choices(set(p))
            assert all(choices({10, 15, k}) for k in (8, 18))


def check_sixteen(exe):
    g = sixteen.target()
    queries = []
    for h, k in combinations(sixteen.H, 2):
        for j in (k, 2*(k-sixteen.A)):
            q = g.copy()
            sixteen.join(q, h, j)
            queries.append(q)
    assert len(queries) == 20
    assert not sixteen.survivors(exe, queries, 5)


def graphs(n):
    rows = subprocess.check_output([os.environ.get('GENG','geng'), '-qfd2', str(n)])
    for line in rows.splitlines():
        assert line[0] == n+63
        bits = ((c-63) >> i & 1 for c in line[1:] for i in range(5,-1,-1))
        a = [set() for _ in range(n)]
        for j in range(n):
            for i in range(j):
                if next(bits):
                    a[i].add(j)
                    a[j].add(i)
        yield a


def matchings(a, t):
    unmatched = set(range(len(a)))
    covered = set().union(*t)

    def visit(available, pairs):
        if not available:
            mate = {x:y for b in pairs for x in b for y in b if y != x}
            live = set(mate)
            while live:
                keep = {x for x in live if a[mate[x]] & (live-{x})}
                if keep == live:
                    return
                live = keep
            yield pairs
            return
        x = min(available-covered or available)
        rest = available-{x}
        if x in covered:
            yield from visit(rest, pairs)
        for y in rest & a[x]:
            if not a[x] & a[y]:
                yield from visit(rest-{y}, pairs+[{x,y}])

    yield from visit(unmatched, [])


class Side:
    def __init__(self, a, t, pairs):
        self.a, self.t, self.pairs = a, t, pairs
        unpaired = set(range(len(a))) - set().union(*pairs)
        self.atoms = pairs + [{x} for x in unpaired]
        self.cache = {}

    def fails(self, blocked):
        def choose(contexts, forbidden):
            if not contexts:
                return True
            options = min((c-forbidden for c in contexts), key=len)
            return any(choose([c for c in contexts if x not in c],
                              forbidden | self.a[x]) for x in options)
        key = frozenset(blocked)
        if key not in self.cache:
            contexts = self.t + [p for p in self.pairs if not p & blocked]
            self.cache[key] = not choose(contexts, blocked)
        return self.cache[key]

    def flip(self, a, b):
        return not a & b and all(not self.a[x] & b for x in a)

    def fits(self, a, b):
        return self.flip(a, b) and all(not self.a[x] & self.a[y] for x in a for y in b)

    def classes(self, start, group):
        yield group
        for i in range(start, len(self.atoms)):
            if self.fits(group, self.atoms[i]):
                yield from self.classes(i+1, group | self.atoms[i])

    def labels(self, size, paired):
        groups = [set() for _ in range(size)]

        def visit(i):
            if i == len(self.atoms):
                yield tuple(map(frozenset, groups))
                return
            atom = self.atoms[i]
            if len(atom) == 1 and len(self.a[next(iter(atom))]) >= 3:
                yield from visit(i+1)
            for j in range(size):
                if not self.fits(groups[j], atom):
                    continue
                if j < 2*paired and not self.flip(groups[j^1], atom):
                    continue
                groups[j].update(atom)
                yield from visit(i+1)
                groups[j] -= atom

        yield from visit(0)

    def short_lists(self):
        groups = list(self.classes(0, set()))
        singles = [a for a in groups if self.fails(a)]
        doubles = [(a,b) for a in groups for b in groups
                   if not a & b and self.fails(a|b)]
        for a in singles:
            assert not any(self.flip(a,d) and not a & e for d,e in doubles)
        if len(self.a) > 9:
            return
        for a,b in doubles:
            for d,e in doubles:
                if (a|b) & (d|e) or not self.flip(a,d):
                    continue
                assert not self.fails(a|e)
                if self.flip(b,e):
                    used = a|b|d|e
                    more = [f for f in groups if not used & f and self.fails(a|e|f)]
                    assert all(f & g for f in more for g in more)

    def rejected(self, k, paired, counts):
        n = len(self.a)
        masks = [m for m in range(1 << k)
                 if all((m >> (2*i) & 3) in (1, 2) for i in range(paired))]
        for labels in self.labels(k, paired):
            counts[0] += 1
            common = (1 << k)-1
            for m in masks:
                blocked = set().union(*(s for i,s in enumerate(labels) if m >> i & 1))
                if self.fails(blocked):
                    common &= m
            if common:
                continue
            counts[1] += 1
            used = [{i for i,s in enumerate(labels) if s&t} for t in self.t]
            if {0,2,3} in used and {1,2,3} in used:
                continue
            counts[2] += 1
            g = [sum(1 << y for y in z) for z in self.a] + [0]*(k+1)
            for i,s in enumerate(labels):
                for x in s | {n+k}:
                    sixteen.join(g, n+i, x)
            for i in range(paired):
                sixteen.join(g, n+2*i, n+2*i+1)
            yield g


def check_small(exe):
    total = [0,0,0]
    for n in range(3, 11):
        cases = 0
        counts = [0,0,0]
        queries = []
        for a in graphs(n):
            t = triangles(a)
            if not t:
                continue
            for pairs in matchings(a, t):
                cases += 1
                side = Side(a, t, pairs)
                side.short_lists()
                queries.extend(side.rejected(3, 1, counts))
                if n <= 9:
                    queries.extend(side.rejected(4, 1, counts))
                    queries.extend(side.rejected(4, 2, counts))
        print(n, cases, *counts, flush=True)
        assert not sixteen.survivors(exe, queries, 1)
        total = [x+y for x,y in zip(total, counts)]
    print('Totals', *total)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_fifteen()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'filter'
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++17',
                        ROOT/'active-extension'/'filter.cpp', '-o', exe], check=True)
        check_sixteen(exe)
        check_small(exe)
