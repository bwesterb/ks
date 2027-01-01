"""030f. Add a nineteenth active ray to the eighteen-vertex contradictions."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import os
import subprocess
import sys
import tempfile

import companions
import eighteen
import seventeen
import sixteen

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent/name) for name in ('large-stars', 'cubic-zero')]
import marked
import nineteen_active as ext


class Seed:
    """A span through two old rays has to be possible on the old graph alone."""
    def __init__(self, g, exe):
        t = eighteen.Extension(g, exe)
        self.omit = set(combinations(range(18), 2)) - set(t.possible_pairs(1))
        self.proved = set()


def generate(old, exe):
    k = 18
    g = ext.extend.insert_active(old, k, 1)
    w = seventeen.Extension(g, exe, k+1)
    tests = {(x,y):eighteen.clique(g, (x,y,k))
             for x,y in combinations(range(k), 2) if not g[x] & g[y]}
    possible = sorted(w.test({t:h for t,h in tests.items() if ext.valid(h,old,k)}, 1))

    def triples(h, start):
        for j in range(start, len(possible)):
            x,y = possible[j]
            if h[x] >> k & 1 or h[y] >> k & 1:
                continue
            t = eighteen.clique(h, (x,y,k))
            if ext.valid(t,old,k):
                yield t, 'tri'
                yield from triples(t, j+1)

    yield from triples(g, 0)
    for i in range(k):
        if i not in w.matched:
            yield eighteen.pair(g, (i,k)), 'pair'


def solve(graphs, exe):
    target = [0]*23
    for i,j in marked.graph() - {(16,21)}:
        sixteen.join(target,i,j)
    assert len(graphs) == 565
    counts = Counter()
    for i,old in enumerate([target] + graphs):
        parent = Seed(old, exe)
        cases = list(generate(old,exe))
        counts.update(tag for g,tag in cases)
        kept = {tuple(g) for g in sixteen.survivors(exe, [g for g,tag in cases], 1)}
        for g,tag in cases:
            if tuple(g) not in kept:
                continue
            counts[tag+'-valid'] += 1
            w = ext.Trial(g, exe, parent)
            assert w.run(tag), (i,tag,g)
            counts['max depth'] = max(counts['max depth'], w.longest)
            counts['nodes'] += w.nodes
            counts['branch' if w.longest else 'single'] += 1
        if i % 25 == 0:
            print(i, dict(counts), flush=True)
    print('final', dict(counts), flush=True)
    assert (counts['tri'], counts['tri-valid'], counts['pair'], counts['pair-valid']) == (
        5619, 4662, 3918, 3917)


def main():
    if not __debug__:
        raise SystemExit('Enable assertions')
    if len(sys.argv) != 7:
        raise SystemExit('Supply all six 030e classifier logs in order')
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td)/'filter'
        subprocess.run([os.environ.get('CXX','g++'), '-std=c++20', '-O3', '-march=native',
                        '-DKS_WIDE_INTERVALS', HERE/'filter.cpp', '-o', exe], check=True)
        graphs = companions.residual(exe, companions.read([Path(p) for p in sys.argv[1:]]))
        solve(graphs, exe)


if __name__ == '__main__':
    main()
