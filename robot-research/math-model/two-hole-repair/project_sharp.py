"""107zv. All five-mark list decompositions of the example 090h."""
from collections import Counter
from itertools import combinations

import project_pair
import nine_sharp as n


def lists():
    old = set(range(19))
    graph = [a & old for a in n.build()[:19]]
    triples = [B for B in combinations(range(19),3)
               if all(i in graph[j] for i,j in combinations(B,2))]
    assert len(triples) == 5
    free = Counter({i:1+int(i in {15,17,18}) for i in old})
    for B in triples:
        free.subtract(B)
    assert min(free.values()) == 0 and max(free.values()) == 1
    pairs = [(i,j) for i,j in combinations(range(19),2)
             if free[i] and free[j] and i in graph[j] and not graph[i]&graph[j]]
    for P in combinations(pairs,3):
        slots = free.copy()
        for E in P:
            slots.subtract(E)
        if min(slots.values()) < 0:
            continue
        s, = slots.elements()
        yield P,s


def dot(u,v):
    terms = [n.mul(w,n.mul(a,b)) for w,a,b in zip([(2,0),n.s,(2,0)],u,v)]
    return tuple(map(sum,zip(*terms)))


def cases():
    V = [tuple(map(n.pair,p)) for p in n.coords]
    for P,s in lists():
        yield 19,V,P,s,n.normal,dot


if __name__ == '__main__':
    n.check()
    inputs = list(cases())
    assert len(inputs) == 8
    stats = project_pair.check(inputs, require_all=False)
    for k in ('bad','valid','x','miss-x','y','miss-y'):
        print(k, stats[19,k])
