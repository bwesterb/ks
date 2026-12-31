"""Exact pentagon turns on three example systems. See 060c."""
from collections import Counter
from itertools import product as assignments
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'one-generator'))
from examples import read, mul
sys.path.insert(0,str(ROOT/'base-types'))
from cubic import product, seeds


def sign(x):
    """Polynomial of degree below d at the positive d-th root of 2."""
    if not any(x):
        return 0
    d=len(x)
    assert d in (2,3)
    scale=8
    while True:
        t=1<<scale
        l,h=t,2*t
        while h>l+1:
            p=(l+h)//2
            if p**d>2*t**d:
                h=p
            else:
                l=p
        if sum(v*(l if v>0 else h)**i*t**(d-1-i) for i,v in enumerate(x))>0:
            return 1
        if sum(v*(h if v>0 else l)**i*t**(d-1-i) for i,v in enumerate(x))<0:
            return -1
        scale*=2


def rings(g):
    def extend(path):
        if len(path)==5:
            if path[0] in g[path[-1]] and path[1]<path[-1]:
                yield path
            return
        for y in g[path[-1]]-set(path):
            if y>path[0]:
                yield from extend(path+[y])
    for i in range(len(g)):
        yield from extend([i])


def stats(name):
    if name=='cubic':
        rays=[v[-i:]+v[:-i] for v in seeds.values() for i in range(3)]
        multiply=product
    else:
        rays,_=read(name+'.txt')
        multiply=mul
    n=len(rays)

    def dot(i,j):
        return tuple(map(sum,zip(*(multiply(x,y) for x,y in zip(rays[i],rays[j])))))

    def side(i,j):
        a,b=multiply(dot(i,j),dot(i,j)),multiply(dot(i,i),dot(j,j))
        return sign(tuple(2*p-q for p,q in zip(a,b)))

    g=[{j for j in range(n) if not any(dot(i,j))} for i in range(n)]
    cmp=[[side(i,j) for j in range(n)] for i in range(n)]
    terms=[]
    total=0
    for ring in rings(g):
        total+=1
        tests=[]
        for i,v in enumerate(ring):
            a,b=ring[i-1],ring[(i+1)%5]
            if cmp[a][b]>0:
                break
            if cmp[a][b]<0:
                continue
            # A common bit matches the two least original non-pivot
            # slots (0) or crosses them (1). We need a NOT sent to b.
            x=min({a}|(g[v]&g[a]))
            y=min({b}|(g[v]&g[b]))
            link=(v,min(x,y),max(x,y))
            tests.append((link,int((a==x)==(b==y))))
        else:
            assert len(tests)<=2
            terms.append(tests)
    variables=sorted({x for t in terms for x,_ in t})
    counts=Counter()
    for bits in assignments(range(2),repeat=len(variables)):
        pick=dict(zip(variables,bits))
        counts[sum(all(pick[x]==b for x,b in t) for t in terms)]+=1
    dist=Counter(map(len,terms))
    return total,dist[0],dist[1],dist[2],len(variables),dict(counts)


if __name__=='__main__':
    expected={'ck31':(70,6,0,12,3,{9:8}),
              'peres33':(72,0,0,36,9,{9:512}),
              'cubic':(93,9,12,0,6,{15:64})}
    for example,row in expected.items():
        result=stats(example)
        print(example,result)
        assert result==row
