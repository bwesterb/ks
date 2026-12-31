"""057zw. Complete the old active graphs on all eleven common rays."""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import eleven_active as extend
from eleven_active import sixteen

F = range(11)


def read(path):
    lines = Path(path).read_text().splitlines()
    assert lines[0] == 'size 11' and lines[-1] == 'complete 11'
    for line in lines[1:-1]:
        y, k, *g = map(int, line.split())
        assert 17 <= y <= 22 and y < k == len(g)
        assert g[y] & ((1 << y)-1) == (1 << y)-(1 << 11)
        yield y, g


class Selection(extend.State):
    def possible_pairs(self, depth):
        # Every old pair context avoiding Y is represented.
        return self.known

    def choices(self, chosen):
        # Y is selected. All other selected vertices are in F.
        options = [x for x in F if x not in chosen and
                   all(not self.g[x] >> u & 1 for u in chosen)]
        for size in range(len(options)+1):
            for extra in combinations(options, size):
                if any(self.g[i] >> j & 1 for i,j in combinations(extra, 2)):
                    continue
                selection = chosen.union(extra)
                if all(not selection.isdisjoint(t) for t in self.triples):
                    yield selection


def verify(exe, g, y, counts):
    n = y+1
    state = Selection(g, exe, n)
    free = {i for i in F if not g[i] & ((1 << y)-(1 << 11))}
    live = extend.possible_leaves(state, g, n, y, sorted(free))
    if state.witness(y, live):
        counts['uniform'] += 1
        return True

    # A new Y-leaf or h can only use vertices with no retained Y-leaf
    # edge. h pairs must already be required pairs spanning X.
    marked = [p for p in state.known if max(p) < 11]
    h_pairs = {p for p in marked if set(p) <= free}
    assert not h_pairs.intersection(live)
    p = len(marked)
    q = sum(max(t) >= 11 and y not in t for t in state.triples)
    t = sum(max(z) < 11 for z in state.triples)
    single = sum(y not in k and max(k) >= 11 for k in state.known)
    counts['split'] += 1
    for size in range(len(free)+1):
        for events in combinations(sorted(live | h_pairs), size):
            if sum(map(len,events)) != len(set().union(*events)):
                continue
            e = sum(z in h_pairs for z in events)
            b = q+sum(len(z) == 2 and z not in h_pairs for z in events)
            s = single+sum(len(z) == 1 for z in events)
            if p > b+e or t+b < 3 or t+p-e < 3 or s+e+b > 8:
                continue
            counts['events'] += 1
            added = [z for z in events if z not in h_pairs]
            graph = extend.add_leaves(g, n, y, added)
            trial = Selection(graph, exe, n+len(added))
            for z in events:
                if z in h_pairs:
                    # Add this edge after recording the pair data.
                    sixteen.join(graph, y, trial.h[z])
            if events and not sixteen.survivors(exe, [graph], 1):
                continue
            counts['placements'] += 1
            if not trial.witness(y):
                return False
    return True


def check(exe, rows):
    counts = Counter()
    print('depth 1',len(rows),flush=True)
    keep = {tuple(g) for g in sixteen.survivors(exe, [g for y,g in rows], 8)}
    rows = [(y,g) for y,g in rows if tuple(g) in keep]
    print('depth 8',Counter(y+1 for y,g in rows),flush=True)
    for y,g in rows:
        if not verify(exe,g,y,counts):
            assert not sixteen.survivors(exe, [g], 34), (y,g)
            counts['depth 34 refutation'] += 1
    print('totals',counts,flush=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    rows = list(read(sys.argv[1]))
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'check'
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                        '-march=native', '-DKS_WIDE_INTERVALS',
                        sixteen.HERE/'filter.cpp', '-o', exe], check=True)
        check(exe, rows)


if __name__ == '__main__':
    main()
