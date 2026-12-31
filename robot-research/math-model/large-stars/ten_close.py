"""057zs. Finish the active graph checks in ten_active.py."""
from collections import Counter
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import eleven_active as extend
from common_active import sixteen


def read(paths):
    rows = {}
    for path in paths:
        f = None
        for line in Path(path).read_text().splitlines():
            if line.startswith('size '):
                assert f is None
                f = int(line.split()[1])
                assert f in (9,10) and f not in rows
                rows[f] = []
            elif line.startswith('complete '):
                assert f == int(line.split()[1])
                f = None
            else:
                y, k, *g = map(int, line.split())
                assert f is not None and 17 <= y <= 2*f and y < k == len(g)
                assert g[y] & ((1 << y)-1) == (1 << y)-(1 << f)
                rows[f].append((y,g))
        assert f is None
    assert set(rows) == {9,10}
    return rows


def check(exe, f, rows):
    print('old common rays', f, 'after depth one', len(rows), flush=True)
    for depth in (8,34):
        keep = {tuple(g) for g in sixteen.survivors(exe, [g for y,g in rows], depth)}
        rows = [(y,g) for y,g in rows if tuple(g) in keep]
        print('depth', depth, 'active counts', Counter(y+1 for y,g in rows), flush=True)
    counts = Counter()
    for y,g in rows:
        assert f == 10
        extend.all_old(exe, g, y+1, y, range(f), counts)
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
