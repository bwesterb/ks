"""057zv. Finish the smaller old active graphs at eleven common rays."""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import eleven_active as extend
from ten_close import read, sixteen


def check(exe, f, rows):
    print('old common rays', f, 'after depth one', len(rows), flush=True)
    for depth in (8,34):
        keep = {tuple(g) for g in sixteen.survivors(exe, [g for y,g in rows], depth)}
        rows = [(y,g) for y,g in rows if tuple(g) in keep]
        print('depth', depth, 'active counts', Counter(y+1 for y,g in rows), flush=True)
    counts = Counter()
    for y, g in rows:
        assert f == 10
        n = y+1
        F = range(f)
        state = extend.State(g, exe, n)
        live = extend.possible_leaves(state, g, n, y, F)
        counts['old singleton'] += sum(len(e) == 1 for e in live)
        counts['old pair'] += sum(len(e) == 2 for e in live)
        for k in range(len(live)+1):
            for subset in combinations(sorted(live), k):
                q = extend.add_leaves(g, n, y, subset)
                if k and not sixteen.survivors(exe, [q], 1):
                    continue
                counts['branches'] += 1
                trial = extend.State(q, exe, n+k)
                extend.place_last(exe, q, n+k, y, F, counts, trial)
    print('extensions', counts, flush=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    rows = read(sys.argv[1:])
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'check'
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                        '-march=native', '-DKS_WIDE_INTERVALS',
                        sixteen.HERE/'filter.cpp', '-o', exe], check=True)
        for f in (9,10):
            check(exe, f, rows[f])


if __name__ == '__main__':
    main()
