"""Build the 097b generator and the unmodified 092 contact solver."""
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'eight-off'))
from run import solver, seven


if __name__ == '__main__':
    work = Path(sys.argv[1]).resolve()
    work.mkdir(parents=True, exist_ok=True)
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                    HERE/'side_frames.cpp', '-o', work/'sides'], check=True)
    seven.source = solver
    for t in (list(map(int, sys.argv[2:])) or range(12, 21)):
        assert 12 <= t <= 20
        seven.build(work, t)
