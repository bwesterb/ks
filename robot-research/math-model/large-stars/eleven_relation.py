"""057zv, 057zw. Generate active contradictions at eleven common rays.
Save stdout for the separate final tests. Progress is written to stderr.
"""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

from two_planes import canonical, extend

HERE = Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    sizes = {int(z) for z in sys.argv[1:]} or {9, 10}
    assert sizes <= {9, 10, 11}
    graphs = {()}
    for n in range(1, max(sizes)+1):
        graphs = {canonical(h) for g in graphs for h in extend(g)}
        print(n, len(graphs), sum(1 for g in graphs if 0 not in g),
              file=sys.stderr, flush=True)
        if n not in sizes:
            continue
        data = ''.join(' '.join(map(str, g))+'\n' for g in sorted(graphs) if 0 not in g)
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                            '-march=native', '-I', HERE.parent, f'-DNUM={n}',
                            '-DKS_WIDE_INTERVALS',
                            HERE/'eleven_relation.cpp', '-o', work/'check'], check=True)
            print('size', n, flush=True)
            subprocess.run([work/'check'], input=data.encode('ascii'), check=True)
            print('complete', n, flush=True)


if __name__ == '__main__':
    main()
