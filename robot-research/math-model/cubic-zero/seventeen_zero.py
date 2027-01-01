"""091e. Recover the ten-context graph and check its exact completion."""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
FULL = [(0,2,10),(1,4,11),(3,13,14),(5,10,12),(13,15,16)]
TEN = FULL + [(2*i,2*i+1,17+i) for i in range(5)]
ELEVEN = TEN + [(4,9,14)]
EXTRA = [(1,6),(2,8),(4,9),(5,15),(6,8),(7,12),(7,13),(9,14),(11,16)]
POLE = [(j,22) for j in range(17,22)]


def graph():
    return {e for b in TEN for e in combinations(b,2)} | set(EXTRA+POLE)


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def mul(x,y):
    # a + b sqrt(3)
    a,b = x
    c,d = y
    return a*c+3*b*d,a*d+b*c


def exact():
    D = ((4,0),(2,0),(-1,1))
    R = [None]*23
    for i,v in [(0,(1,0,0)),(2,(0,1,0)),(10,(0,0,1)),(1,(0,1,1)),
                (3,(1,0,1)),(22,(1,1,1))]:
        R[i] = tuple((q,0) for q in v)
    R[5] = ((1,0),(1,1),(0,0))
    R[8] = ((1,0),(0,0),(3,1))

    def normal(i,j):
        a,b = [list(map(mul,D,R[h])) for h in (i,j)]
        return tuple(add(mul(a[p-2],b[p-1]),mul((-1,0),mul(a[p-1],b[p-2])))
                     for p in range(3))

    for v,i,j in [(17,0,1),(18,2,3),(4,1,5),(19,4,5),(6,1,8),(20,6,22),
                  (7,6,20),(21,8,22),(9,8,21),(11,1,4),(12,5,10),(13,3,7),
                  (14,3,13),(15,5,13),(16,13,15)]:
        R[v] = normal(i,j)
    edges = set()
    for i,j in combinations(range(23),2):
        assert any(z != (0,0) for z in normal(i,j))
        a,b,c = map(mul,D,map(mul,R[i],R[j]))
        if add(a,add(b,c)) == (0,0):
            edges.add((i,j))
    triples = [b for b in combinations(range(23),3)
               if all(e in edges for e in combinations(b,2))]
    assert edges == graph() | {(4,14),(15,17)}
    assert sorted(triples) == sorted(ELEVEN)
    return edges


def masks(edges,bases,chosen=frozenset()):
    for b in bases:
        if chosen.isdisjoint(b):
            for i in b:
                if all((min(i,j),max(i,j)) not in edges for j in chosen):
                    yield from masks(edges,bases,chosen | {i})
            return
    yield sum(1 << (i-17) for i in chosen if i >= 17)


def check():
    complete = exact()
    for name,e,T,num,missing in [
            ('retained',graph(),TEN,121,{0}),
            ('listed',complete,TEN,81,{0,3}),
            ('geometric',complete,ELEVEN,53,{0,3,20,21,23,29,31})]:
        words = Counter(masks(e,T))
        assert sum(words.values()) == num
        assert set(range(32))-words.keys() == missing
        print(name,num,len(words),'absent',sorted(missing))
        omissible = [b for b in T if 0 not in masks(e,[c for c in T if c!=b])]
        assert omissible == T[10:]


def recover(paths):
    sys.path[:0] = [str(HERE.parent/x) for x in ('active-extension','active-rays')]
    import eighteen
    from verify import isomorphic
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'filter'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-march=native','-std=c++17',
                        HERE.parent/'active-extension'/'filter.cpp','-o',exe],check=True)
        graphs = eighteen.order17(exe,paths)

    def contexts(g):
        return len(g)-18+sum((g[i]&g[j]&((1<<j)-1)).bit_count()
                            for i in range(17) for j in range(i) if g[i]>>j&1)

    counts = Counter(map(contexts,graphs))
    print(sorted(counts.items()))
    assert counts == {10:1,11:16,12:31,13:9}
    target = [0]*23
    for i,j in graph():
        target[i] |= 1<<j
        target[j] |= 1<<i
    assert isomorphic(next(g for g in graphs if contexts(g)==10),target)
    for i,j in combinations(range(5),2):
        assert (target[2*i]|target[2*i+1])&(target[2*j]|target[2*j+1])&((1<<17)-1)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
    if len(sys.argv)>1:
        recover(sys.argv[1:])
