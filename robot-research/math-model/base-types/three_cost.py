"""056bm. Nine bases on 21 rays trying to rule out a given ray at one."""
from collections import Counter
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import nine_cost

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(ROOT/'active-extension'))
import eighteen


def contexts(g,n):
    pairs=len(g)-n-1
    triples=sum((g[i]&g[j]&((1<<j)-1)).bit_count()
                for i in range(n) for j in range(i) if g[i]>>j&1)
    return pairs+triples


def check17(paths):
    with tempfile.TemporaryDirectory() as t:
        exe = Path(t)/'filter'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native',
                        '-std=c++17',ROOT/'active-extension'/'filter.cpp',
                        '-o',exe],check=True)
        counts=Counter(contexts(g,17) for g in eighteen.order17(exe,paths))
        print('order 17, contexts',sorted(counts.items()))
        assert min(counts)>9


def check18(jobs):
    nine_cost.enumerate_graphs(jobs,3)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    if len(sys.argv)>1:
        check17(sys.argv[1:])
    else:
        check18([5,6])
