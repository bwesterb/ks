"""Sharp 20-ray, two-terminal cost from the k <= 4 order-18 log.

Also test three coplanar terminals with nine bases and 21 covered rays.
"""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / sub) for sub in
                ('active-extension', 'connectivity', 'active-rays', 'active-audit')]
import four_horizontal
import seventeen
import sixteen


def example():
    # Order-20 graph, all triangles and all extra pairs required.
    vertices = range(20)
    rays = four_horizontal.integer_zero.R[:20]
    N = [{j for j in vertices if sum(x*y for x,y in zip(v,rays[j]))==0}
         for v in rays]
    bases = [{i,j,k} for i,j,k in combinations(vertices,3)
             if j in N[i] and k in N[i]&N[j]]
    extras = [(i,j) for i,j in combinations(vertices,2)
              if j in N[i] and not N[i]&N[j]]
    assert len(bases)==11 and len(extras)==5

    def works(T,S=frozenset(),B=frozenset({17,18})):
        choices = [t-B for t in T if t.isdisjoint(S)]
        if not choices:
            return True
        return any(works(T,S|{i},B|N[i]) for i in min(choices,key=len))

    assert not works(bases)
    assert all(works([r for r in bases if r!=t]) for t in bases)
    for i,j in extras:
        N[i].remove(j)
        N[j].remove(i)
        assert works(bases)
        N[i].add(j)
        N[j].add(i)
    print('all 11 bases and 5 extras necessary')


def three_labels(exe,graphs):
    # All contexts are necessary when there are exactly nine.
    eligible = Counter()
    assigned = Counter()
    trials = []
    for q in graphs:
        g,P = four_horizontal.active_data(q,18)
        k = len(P)
        t = sum((g[i]&g[j]&((1<<j)-1)).bit_count()
                for i in range(18) for j in range(i) if g[i]>>j&1)
        if k+t != 9 or k<3:
            continue
        eligible[k] += 1
        for H in four_horizontal.assignments(g,P,3,0):
            if all(H):
                assigned[k] += 1
                trials.append(four_horizontal.with_labels(g,H,0,state=True))
    print('three labels at 21 rays',sorted(eligible.items()),sorted(assigned.items()))
    for depth in (1,8,34):
        trials = sixteen.survivors(exe,trials,depth)
        print('depth',depth,'left',len(trials))
    assert not trials


def main():
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('Run python3 -B four_cost.py /path/to/k04')
    example()
    counts,graphs = seventeen.read(sys.argv[1:],18)
    assert counts == [1442629,1842132509,208880102,69499037,18813]
    print('retained pair counts',sorted(Counter(len(g)-19 for g in graphs).items()))
    with tempfile.TemporaryDirectory() as t:
        exe = Path(t)/'filter'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',
                        ROOT/'active-extension'/'filter.cpp','-o',exe],check=True)
        four_horizontal.two_labels(exe,graphs)
        three_labels(exe,graphs)


if __name__ == '__main__':
    main()
