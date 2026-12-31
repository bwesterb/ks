"""057zx. Twelve rays outside two planes with absent normals."""
from pathlib import Path
import os
import subprocess
import tempfile

from two_planes import canonical, extend

HERE = Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    graphs = {()}
    for n in range(1, 13):
        # Extend by a vertex of minimum degree. Only the final
        # graphs must have no isolated vertices.
        graphs = {canonical(h) for g in graphs for h in extend(g)
                  if (n < 12 or h[-1]) and
                  all(x.bit_count() >= h[-1].bit_count() for x in h)}
        print(n, len(graphs), sum(1 for g in graphs if 0 not in g), flush=True)
    data = ''.join(' '.join(map(str, g))+'\n' for g in sorted(graphs) if 0 not in g)
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                        HERE/'external_twelve.cpp', '-o', work/'check'], check=True)
        subprocess.run([work/'check'], input=data.encode('ascii'), check=True)


if __name__ == '__main__':
    main()
