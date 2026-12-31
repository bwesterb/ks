"""075b. Verify the small integer input and the combinatorics after extension."""
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'base-types'))
from profiles import bits, rows


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def cross(x, y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))


def cap(p, x):
    test = 2*dot(p,x)**2 - dot(p,p)*dot(x,x)
    assert test
    return test > 0


def triples(g):
    return [x|y|z for x,y,z in combinations(g,3) if g[x]&y and g[x]&z and g[y]&z]


def original():
    file = HERE.parents[1]/'experiments/forced-rays/always-1-on-30.txt'
    R = [tuple(map(int, row.split())) for row in file.read_text().splitlines()
         if row and row[0]!='#']
    F = [(17,1,2),(-1,9,4),(-1,-5,11)]
    A = [(0,2,-1),(1,1,-2),(1,2,1)]
    p = (52,81,-27)
    assert len(R)==30 and all(any(cross(x,y)) for x,y in combinations(R+F,2))
    assert all(not dot(x,y) for x,y in combinations(F,2))
    assert [[v for v in R if not dot(v,x)] for x in F]==[[a] for a in A]
    L,M,N = [cross(x,a) for x,a in zip(F,A,strict=True)]
    assert dot(L,cross(M,N)) == -2058
    g = {1<<i:sum(1<<j for j,y in enumerate(R) if not dot(x,y)) for i,x in enumerate(R)}
    B = triples(g)
    assert len(B)==17 and sum(m.bit_count() for m in g.values())==136
    selected = sum(1<<i for i,x in enumerate(R) if cap(p,x))
    assert selected.bit_count()==9 and not any(cap(p,x) for x in F)
    assert list(rows(g,B,extra=sum(g)))==[selected]
    ends = [1<<R.index(a) for a in A]
    assert all(x&selected for x in ends)
    for v in g:
        assert any(not t & v and t & sum(ends)!=sum(ends)
                   for t in rows(g,[b for b in B if not b&v],banned=v))
    return g,ends,selected


def verify(lengths):
    g, ends, selected = original()
    axes = [1<<i for i in range(30,33)]

    def edge(u,v):
        g[u]=g.get(u,0)|v
        g[v]=g.get(v,0)|u

    for u,v in combinations(axes,2):
        edge(u,v)
    for n,x,s in zip(lengths,axes,ends,strict=True):
        prev=s
        for j in range(n):
            y,a,b = (1<<i for i in range(len(g),len(g)+3))
            selected|=y
            for u,v in combinations((y,a,b),2):
                edge(u,v)
            edge(x,y)
            edge(prev,b)
            prev=a
        edge(prev,s)
    B = triples(g)
    assert len(g)==33+3*sum(lengths) and len(B)==18+sum(lengths)
    assert [b for b in B if not b&selected]==[sum(axes)]
    assert all(not g[x]&selected for x in bits(selected))
    assert not any(rows(g,B))
    for v in g:
        assert any(rows(g,[b for b in B if not v&b],banned=v))
    print(lengths,len(g),'rays',len(B),'bases, ray-critical')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify((2,2,2))
    verify((2,3,4))
