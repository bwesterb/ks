"""091q. Cover four arbitrary frames over the angle between two stars."""

from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from star_margin import table

HERE = Path(__file__).resolve().parent
SHARDS = 256


def run(jobs):
    data = ''.join(f'{l} {h}\n' for l, h in table())
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'check'
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-march=native',
                        '-std=c++20', HERE/'four_frames.cpp', '-o', exe],
                       check=True)

        def one(j):
            out = subprocess.run([exe, str(j), str(SHARDS)], input=data,
                                 text=True, stdout=subprocess.PIPE, check=True)
            row = tuple(map(int, out.stdout.split()))
            assert len(row) == 6 and row[0] == j
            return row

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            rows = []
            for f in as_completed([pool.submit(one, j) for j in range(SHARDS)]):
                row = f.result()
                rows.append(row)
                print(*row, flush=True)

    assert sorted(r[0] for r in rows) == list(range(SHARDS))
    assert len({r[1] for r in rows}) == 1
    nodes, passed, pruned = (sum(r[i] for r in rows) for i in [2, 3, 4])
    assert nodes == 2*(passed+pruned)-1
    print('nodes', nodes, 'passed', passed, 'pruned', pruned,
          'depth', max(r[5] for r in rows))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run(int(sys.argv[1]) if len(sys.argv)>1 else 1)
