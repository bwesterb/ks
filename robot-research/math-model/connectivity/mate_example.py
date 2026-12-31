"""Feed the mandatory graph of the 25-ray example to degree_four.cpp."""
from itertools import combinations, permutations, product
from pathlib import Path
import subprocess
import sys

source = Path(__file__).resolve().parents[2]/'experiments/forced-rays/always-1-on-25.txt'
rays = [tuple(map(int,s.split())) for s in source.read_text().splitlines()
        if s.strip() and not s.startswith('#')]
order = [12,20,15,17,8,9,10,11,13,14,18,19,21,22,23,24,0,3,1,7,2,4,5,6,16]
assert len(rays)==len(set(order))==25
v = [rays[i] for i in order]
adj = [{j for j,y in enumerate(v) if not sum(a*b for a,b in zip(x,y))} for x in v]
bare = [0]*25
for i,j,k in combinations([*range(18),24],3):
    if j in adj[i] and k in adj[i]&adj[j]:
        for x,y in permutations((i,j,k),2):
            bare[x] |= 1<<y

def check(g):
    for p in permutations(range(3)):
        for t in product(range(2),repeat=3):
            labels = [*range(18),*(18+2*p[i]+(a^t[i]) for i in range(3)
                                    for a in range(2)),24]
            if g == [sum(1<<j for j,y in enumerate(labels) if y in adj[x])
                     for x in labels]:
                return True
    return False

if __name__ == '__main__':
    assert __debug__ and len(sys.argv)==2
    data = ' '.join(map(str,bare))+'\n'
    s = subprocess.check_output([sys.argv[1],'--example'],input=data,text=True)
    n,r,c,*g = map(int,s.split())
    assert (n,r,c)==(25,4,1) and check(g)
    print('The only surviving graph agrees with the known 25 rays.')
