"""057zzbg. Verify odd covers of length five for the covered exceptions."""
from itertools import combinations, product
from pathlib import Path
import sys
from singleton_obstructions import colours

HERE = Path(__file__).resolve().parents[1]/'three-colours'
sys.path.insert(0,str(HERE))
from seventeen import graph, extra, Y


def check(g):
    n = len(g)
    bases = [(i,j,k) for i,j,k in combinations(range(n),3)
             if g[i]&g[j]&(1<<k) and g[i]>>j&1]
    assert set(range(n))=={i for b in bases for i in b}
    W = list(colours(g,bases))
    pairs = {u^v for u,v in combinations(W,2)}
    full = (1<<n)-1
    assert any((full^p^w) in pairs for p in pairs for w in W)


if __name__ == '__main__':
    assert __debug__
    for a in product(range(3),repeat=4):
        check(graph(Y+extra(a)))
    cases = (HERE/'colourings18.txt').read_text().splitlines()
    assert len(cases)==77
    for line in cases:
        check([int(s) for s in line.split('|')[0].split()])
    print('81 extensions on 17 rays, 77 candidate graphs on 18')
