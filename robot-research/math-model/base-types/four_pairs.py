"""056bo. Four pairs using one horizontal ray in nine prescribed bases."""
from itertools import combinations, product
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'active-extension'))
import sixteen

slots=tuple((i,j) for i in range(4) for j in range(4) if i or j<2)
index={a:i+8 for i,a in enumerate(slots)}
# Y is the common horizontal, Z the other horizontal, X the prescribed pole.
Y,Z,X=22,23,24


def possible(a,b):
    if b<a:
        a,b=b,a
    step=(b[1]-a[1])%4
    return step==2 if a[0]==b[0] else step in (1,2)


def arrangements():
    triples=[]
    for group in combinations(range(4),3):
        for j in range(4):
            t=tuple((i,(j+k)%4) for k,i in enumerate(group))
            if all(a in index for a in t):
                triples.append(t)
    for T in combinations(triples,4):
        used=set().union(*T)
        if len(used)!=12:
            continue
        a,b=sorted(set(slots)-used)
        if a[0]!=b[0] and possible(a,b):
            yield T+((a,b),)


def graphs(T):
    g=[set() for _ in range(25)]

    def join(a,b):
        g[a].add(b)
        g[b].add(a)

    for i in range(4):
        for a,b in combinations((2*i,2*i+1,Y),2):
            join(a,b)
    for i,j in slots:
        join(index[i,j],2*i+j%2)
    for t in T:
        for a,b in combinations(t,2):
            join(index[a],index[b])
    for a in T[-1]:
        join(index[a],Z)
    join(X,Y)
    join(X,Z)
    assert all(len(g[a]&g[b])<=1 for a,b in combinations(range(25),2))

    # Additional triangles are allowed. A new perpendicular pair cannot
    # close a four-cycle. All optional edges join different outer bases.
    def allowed(a,b):
        return not any(g[v]&g[b] for v in g[a])

    rows=set()
    for chosen in product(*T):
        if any(i==k and (j-l)%2 for (i,j),(k,l) in combinations(chosen,2)):
            continue
        rows.add(frozenset((index[a],index[b]) for a,b in combinations(chosen,2)
                           if possible(a,b) and allowed(index[a],index[b])))
    seen=set()

    def visit(remaining):
        if not remaining:
            seen.add(tuple(sum(1<<j for j in row) for row in g))
            return
        shortest=min(remaining,key=lambda r:(len(r),sorted(r)))
        for a,b in sorted(shortest):
            join(a,b)
            rest={frozenset((i,j) for i,j in r if allowed(i,j))
                  for r in remaining if (a,b) not in r}
            visit(rest)
            g[a].remove(b)
            g[b].remove(a)
    visit(rows)
    return [list(g) for g in sorted(seen)]


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/'filter'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',
                        ROOT/'active-extension'/'filter.cpp','-o',exe],check=True)
        for T in arrangements():
            cases=graphs(T)
            left=sixteen.survivors(exe,cases,1)
            print(' '.join(''.join(f'{a}{b}' for a,b in t) for t in T),
                  len(cases),len(left),flush=True)
            assert not left


if __name__=='__main__':
    main()
