"""057zu. At Y=1, drop X and every context using X."""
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
    for n in range(1, 12):
        graphs = {canonical(h) for g in graphs for h in extend(g)}
        print(n, len(graphs), sum(1 for g in graphs if 0 not in g), flush=True)
        if n < 10:
            continue
        data = ''.join(' '.join(map(str, g))+'\n' for g in sorted(graphs) if 0 not in g)
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                            '-march=native', '-I', HERE.parent, f'-DKS_OMIT_SECOND={n}',
                            HERE/'one_normal.cpp', '-o', work/'check'], check=True)
            subprocess.run([work/'check'], input=data.encode('ascii'), check=True)


if __name__ == '__main__':
    main()
