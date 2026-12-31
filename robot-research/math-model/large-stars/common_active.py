"""057zr. A contradiction at X on at most 17 active rays would
leave at least eleven common nonorthogonal rays with any Y.
Supply the complete order-17 log(s) of 030c.
"""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'active-extension'))
import eighteen
import seventeen
import sixteen
import example


def omitted(g, n):
    """If Y is absent, mark n-10 of its neighbours."""
    mask = (1 << n)-1
    for marks in combinations(range(n), n-10):
        leaves = sum(1 << x for x in marks)
        if any((w & leaves).bit_count() > 1 for w in g[:n]):
            continue
        if any((g[x] >> z & 1) and (g[x] & g[z] & mask)
               for x, z in combinations(marks, 2)):
            continue
        return True
    return False


def included(exe, g, n):
    """Complete only the unknown active edges incident to Y."""
    mask = (1 << n)-1
    for y in range(n):
        free = []
        for x in range(n):
            if x == y or g[x] >> y & 1 or g[x] & g[y] & mask:
                continue
            if any(g[x] >> z & 1 and g[z] & g[y] & mask for z in range(n)):
                continue
            free.append(x)
        if n == 15:
            # The complete graph is known at fifteen.
            free = []
        known = (g[y] & mask).bit_count()
        trials = []
        for k in range(max(0, n-11-known), len(free)+1):
            for extra in combinations(free, k):
                q = g.copy()
                for x in extra:
                    sixteen.join(q, x, y)
                if extra:
                    trials.append(q)
                else:
                    yield y, q
        if trials:
            for q in sixteen.survivors(exe, trials, 1):
                yield y, q


def outside(g, n, y, state):
    """Possible additional contexts using a new neighbour of Y."""
    F = [x for x in range(n) if x != y and not (g[y] >> x & 1)]
    assert len(F) == 10
    trials = []
    for x in F:
        if x in state.matched:
            continue
        q = g + [0, 0]
        u = len(g)
        for i, j in [(u, y), (u, x), (u+1, x), (u+1, u), (u+1, state.v)]:
            sixteen.join(q, i, j)
        trials.append(q)
    for x, z in combinations(F, 2):
        if g[x] & g[z] & ((1 << n)-1) or (x,z) in state.known:
            continue
        q = g + [0]
        for j in [x, z, y]:
            sixteen.join(q, len(g), j)
        sixteen.join(q, x, z)
        trials.append(q)
    return trials


class WithY(seventeen.Extension):
    def choose(self, y):
        pairs = self.possible_pairs(1)
        failed = set()
        for S in self.choices({y}):
            rules = set(self.conflicts(S, pairs))
            if not failed.isdisjoint(rules):
                continue
            tests = {k:self.query(*k) for k in rules-self.proved}
            left = self.test(tests, 1)
            self.proved.update(tests.keys()-left)
            failed.update(left)
            if not left:
                assert rules <= self.proved and y in S
                assert all(len(S.intersection(t)) == 1 for t in self.triples)
                return sorted(S)
        raise AssertionError('no witness')


def verify(exe, graphs, n):
    count = tests = 0
    for i, g in enumerate(graphs):
        assert not omitted(g, n)
        for y, q in included(exe, g, n):
            count += 1
            state = WithY(q, exe, n)
            trials = outside(q, n, y, state)
            tests += len(trials)
            assert not sixteen.survivors(exe, trials, 1)
            print('size', n, 'input', i, 'Y', y, 'choice', *state.choose(y))
    print('size', n, 'inputs', len(graphs), 'high cases', count, 'outside tests', tests)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'check'
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                        '-march=native', sixteen.HERE/'filter.cpp', '-o', exe],
                       check=True)
        verify(exe, [example.verify()], 15)
        verify(exe, [sixteen.target()], 16)
        verify(exe, eighteen.order17(exe, sys.argv[1:]), 17)


if __name__ == '__main__':
    main()
