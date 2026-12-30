"""Exact witness for the two-pentagon cut, standard Python only."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'pentagon-cuts'))
from hull import coords, decompose

A = (0,1,2,3,4)
B = (0,1,5,6,4)
def pair(a,b):
    return tuple(sorted((a,b)))

edges = {pair(r[i-1],r[i]) for r in (A,B) for i in range(5)}
values = {e:Q(0) for e in edges}
for ring,x in [(A,(3,4,6,6,4)),(B,(3,0,9,9,3))]:
    for i,k in enumerate(x):
        p = pair(ring[i-1],ring[(i+1)%5])
        assert values.setdefault(p,Q(k,12)) == Q(k,12)

def check():
    C = lambda a,b: values[pair(a,b)]
    for i,j in edges:
        for v in set(range(7))-{i,j}:
            if C(v,i)+C(v,j)>1:
                return False
    for i,j,k,l in permutations(range(7),4):
        if all(pair(a,b) in edges for a,b in [(i,j),(j,k),(k,l)]):
            if C(i,k)+C(i,l)+C(j,l)<1:
                return False
    return True

free = sorted(set(combinations(range(7),2))-values.keys())
assert free == [(2,5),(2,6),(3,5),(3,6)]
values.update(zip(free,[Q(i,12) for i in (3,0,3,6)]))
assert check() and all(0<=v<=1 for v in values.values())
cycles = {frozenset(pair(r[i-1],r[i]) for i in range(5))
          for r in permutations(range(7),5)
          if all(pair(r[i-1],r[i]) in edges for i in range(5))}
assert len(cycles)==2
assert not any(set(combinations(t,2))<=edges for t in combinations(range(7),3))

def diagonals(r):
    return tuple(values[pair(r[i-1],r[(i+1)%5])] for i in range(5))

for r in (A,B):
    x = diagonals(r)
    parts = decompose(x)
    assert sum(t for t,_ in parts)==1 and all(t>0 for t,_ in parts)
    assert all(sum(t*y[i] for t,y in parts)==x[i] for i in range(5))
    print(r, x, 'components:', len(parts))
D,_ = coords(diagonals(A))
_,w = coords(diagonals(B))
print('excess over 1:', D+w[0]+w[2]-1)
assert D+w[0]+w[2]-1 == Q(1,12)
