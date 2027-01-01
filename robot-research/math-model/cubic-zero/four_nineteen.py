"""091m. Four pair requirements among ten on nineteen active rays."""
import argparse
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import tempfile

import nineteen_pole as base
import small_contexts
import eighteen
import seventeen
import sixteen

N = 19


class Four(eighteen.Extension):
    # The four compulsory pairs already exhaust the allowance.
    def possible_pairs(self, depth):
        return self.known


def repeated_normals(g):
    """Try equality of two labels. The other labels may coincide too."""
    mask = (1 << N) - 1
    groups = [(g[2*i] | g[2*i+1]) & mask for i in range(4)]
    for i, j in combinations(range(4), 2):
        if groups[i] & groups[j]:
            continue

        def image(x):
            return N+i if x == N+j else x-int(x > N+j)

        h = [0]*(len(g)-1)
        for a,b in combinations(range(len(g)),2):
            if seventeen.adjacent(g,a,b):
                sixteen.join(h,image(a),image(b))
        yield h


def extend(exe, graphs):
    # The extension routines of 030d use A as the size of the active part.
    totals = Counter()
    old = eighteen.A, eighteen.ACTIVE
    try:
        eighteen.A, eighteen.ACTIVE = N, range(N)
        for i,g in enumerate(graphs):
            checker = Four(g,exe)
            assert len(checker.known) == 4
            for depth in (1,8):
                if checker.witness(depth) is not None:
                    totals[depth] += 1
                    break
            else:
                raise RuntimeError(f'unresolved extension {i}')
    finally:
        eighteen.A, eighteen.ACTIVE = old
    print('extensions',totals,flush=True)
    return totals


def residual(work,path):
    counts,graphs = seventeen.read([path],N)
    assert counts[:2] == [4142,5887201307] and counts[3:] == [215397500,273]
    return reduce_graphs(work,graphs)


def reduce_graphs(work,graphs):
    exe = work/'filter'
    subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',
                    '-DKS_WIDE_INTERVALS',base.ROOT/'active-extension'/'filter.cpp',
                    '-o',exe],check=True)
    by_size = Counter(small_contexts.signature(g,N) for g in graphs)
    print('by size',by_size,flush=True)
    assert by_size == {(4,9):135,(4,10):138}
    unique = {}
    for g in graphs:
        unique.setdefault(seventeen.relabel(g,N),g)
    assert len(unique)==144
    left = sixteen.survivors(exe,list(unique.values()),34)
    print('grouped',len(unique),'after intervals',len(left),flush=True)

    assert len(left)==38
    left = sixteen.survivors(exe,left,64)
    print('depth 64',len(left),flush=True)
    assert len(left)==9
    assert all(small_contexts.signature(g,N)==(4,10) for g in left)
    return exe,left


def check(exe,left):
    folds = [h for g in left for h in repeated_normals(g)]
    weak = sixteen.survivors(exe,folds,1)
    strong = sixteen.survivors(exe,weak,8)
    print('repeated normals',len(folds),len(weak),len(strong),flush=True)
    assert [len(folds),len(weak),len(strong)]==[8,2,0]
    assert extend(exe,left) == {1:3,8:6}


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log',type=Path,help='complete 19 4 4 classifier output')
    path = parser.parse_args().log
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        if path is None:
            exe = base.build(work)
            path = work/'result'
            with path.open('w') as f:
                subprocess.run([exe,'19','4','4'],stdout=f,check=True)
        check(*residual(work,path))


if __name__ == '__main__':
    main()
