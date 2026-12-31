"""Check the unrestricted survivors in 049zzd exactly over Q[t], t^3=t+1."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'three-colours'))
from seventeen import graph, match, Y


def sub(u,v):
    return tuple(a-b for a,b in zip(u,v))


def mul(u,v):
    c = [0]*5
    for i,a in enumerate(u):
        for j,b in enumerate(v):
            c[i+j] += a*b
    return (c[0]+c[3], c[1]+c[3]+c[4], c[2]+c[4])


def cross(u,v):
    return tuple(sub(mul(u[i-2],v[i-1]),mul(v[i-2],u[i-1]))
                 for i in range(3))


O, I, t = (0,0,0), (1,0,0), (0,1,0)
zero = (O,O,O)


def dual(u):
    return (u[0],mul(u[1],t),u[2])


def perp(u,v):
    p = [mul(a,b) for a,b in zip(dual(u),v)]
    return all(sum(row)==0 for row in zip(*p))


def plastic():
    v = [None]*15
    v[1],v[9],v[13] = (I,O,O),(O,I,O),(O,O,I)
    v[5],v[14] = (I,I,O),(O,I,t)
    for i,j,k in [(0,13,5),(6,1,14),(11,5,14),(2,14,11),
                  (10,5,6),(4,9,11),(3,9,10),(8,0,14),(12,4,6),(7,2,13)]:
        v[i] = cross(dual(v[j]),dual(v[k]))
    return v


def check():
    v = plastic()
    h = [sum(1<<j for j,y in enumerate(v) if perp(x,y)) for x in v]
    assert h==[8480,25152,18560,1792,6656,11265,21506,12292,
               16393,8218,104,16436,208,675,2374]
    for x,y in combinations(v,2):
        assert cross(x,y)!=zero
        u = cross(dual(x),dual(y))
        if all(cross(u,z)!=zero for z in v):
            assert sum(perp(u,z) for z in v)==2
    loose = [i for i,g in enumerate(h) if not any(
        g>>j&1 and g&k for j,k in enumerate(h))]
    assert loose==[3,4,7,8,10,12]
    assert [(i,j) for i,j in combinations(loose,2)
            if h[i]>>j&1]==[(3,8),(3,10),(4,12),(7,12)]
    return h


if __name__=='__main__':
    full = graph(Y)
    faces = [i for i,t0 in enumerate(Y) if sum(map(abs,t0))==2]
    i,j = next((i,j) for i,j in combinations(faces,2) if full[i]>>j&1)
    partial = full.copy()
    partial[i] ^= 1<<j
    partial[j] ^= 1<<i
    refs = [full,partial,check()]
    for line in sys.stdin:
        n,*g = map(int,line.split())
        hits = [h for h in refs if n==len(g)==len(h) and match(h,g)]
        assert len(hits)==1
        refs.remove(hits[0])
    assert not refs
    print('Matched both graphs on thirteen rays and the graph on fifteen.')
