"""053. Coplanar terminal types. Give the 030c order-17 log(s) to repeat the lower bound."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import gcd
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'connectivity'))
import smaller_components as sc
import seventeen
import sixteen
from integer_zero import R as INTEGER


def labelled(kind):
    if kind == 'A':
        triples = [(0,2,4),(0,6,7),(2,8,9),(5,10,11),
                   (6,10,12),(7,14,15),(8,11,13),(9,14,16)]
        extra = [(1,13),(1,16),(3,12),(3,15)]
    else:
        assert kind == 'B'
        triples = [(0,2,6),(1,4,7),(3,8,9),(5,8,10),
                   (6,11,12),(7,9,11),(7,13,14),(12,15,16)]
        extra = [(3,15),(5,12),(10,13),(14,16)]
    g = [0]*17
    for t in triples:
        for i,j in combinations(t,2):
            sixteen.join(g,i,j)
    for i,j in extra + [(0,1),(2,3),(4,5)]:
        sixteen.join(g,i,j)
    return sixteen.augment(g,3)


def partitions(n, count=0, prefix=()):
    if n == 0:
        if count == 3:
            yield prefix
        return
    for j in range(min(count+1, 3)):
        yield from partitions(n-1, max(count,j+1), prefix+(j,))


def merge(g):
    pairs = [{x for x in range(17) if seventeen.adjacent(g,h,x)}
             for h in range(17,len(g)-1)]
    a = [{j for j in range(17) if seventeen.adjacent(g,i,j)} for i in range(17)]
    assert all(len(p) == 2 for p in pairs)
    for assignment in partitions(len(pairs)):
        groups = [set() for _ in range(3)]
        for t, j in zip(pairs, assignment):
            groups[j].update(t)
        if any(a[x]&a[y] or (y in a[x] and {x,y} not in pairs)
               for part in groups for x,y in combinations(part,2)):
            continue
        q = [v & ((1<<17)-1) for v in g[:17]] + [0]*4
        for i, part in enumerate(groups):
            for j in part | {20}:
                sixteen.join(q,17+i,j)
        yield q


def verify_cases(paths):
    counts, graphs = seventeen.read(paths)
    assert counts == [776579,1477789357,133530797,28323801,16765]
    reps = {}
    for g in graphs:
        reps.setdefault(seventeen.relabel(g),g)
    assert len(reps) == 1386
    cases = [q for g in reps.values() for q in merge(g)]
    assert len(cases) == 955
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'filter'
        subprocess.run([os.environ.get('CXX','c++'), '-O3', '-std=c++17',
                        ROOT/'active-extension/filter.cpp', '-o',exe],check=True)
        sc.check_sixteen(exe)
        for depth, expected in [(1,4),(34,2)]:
            cases = sixteen.survivors(exe, cases, depth)
            print('Depth', depth, 'left', len(cases))
            assert len(cases) == expected
    assert {tuple(g) for g in cases} == {tuple(labelled(c)) for c in 'AB'}


def type_counts(adj, boundary):
    bases = sc.triangles(adj)
    assert set.union(*bases) == set(range(len(adj)))

    def visit(selected, forbidden):
        available = [t-forbidden for t in bases if selected.isdisjoint(t)]
        if not available:
            yield ''.join('1' if i in selected else '0' for i in boundary)
            return
        for x in min(available, key=len):
            yield from visit(selected | {x}, forbidden | adj[x])
    return Counter(visit(set(),set()))


def check_four():
    sc.check_fifteen()
    rays = json.loads(sc.ex.SOURCE.read_text())['rays']
    h = [8,10,15,18]
    counts = type_counts(sc.ex.edges(rays[:19]),h)
    print('Four', sorted(counts.items()))
    assert '0000' not in counts and sum(k.count('1') == 1 for k in counts) == 4


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def neg(x):
    return -x[0],-x[1]


def mul(x,y):
    a,b = x
    c,d = y
    return a*c+5*b*d, a*d+b*c


def normal(u):
    h = gcd(*(a for z in u for a in z))
    assert h
    return tuple((a//h,b//h) for a,b in u)


def golden():
    # Coordinates relative to the orthogonal frame of squared lengths
    # sqrt(5), sqrt(5)-1, 1. Integer pairs encode a + b sqrt(5).
    D = ((0,1),(-1,1),(1,0))
    V = [None]*21
    for j,v in [(0,(1,0,0)),(1,(0,1,0)),(17,(0,0,1)),(2,(0,1,1)),(4,(1,0,1))]:
        V[j] = tuple((q,0) for q in v)

    def perp(x,y):
        a,b = [[mul(c,d) for c,d in zip(v,D)] for v in (x,y)]
        return normal([add(mul(a[i-2],b[i-1]),neg(mul(a[i-1],b[i-2]))) for i in range(3)])

    for i,j,k in [(6,0,2),(7,1,4),(11,6,7),(9,7,11),(12,6,11),(3,2,9),(5,4,12),
                  (18,2,3),(19,4,5),(20,17,18),(8,3,9),(10,5,8),(13,7,10),
                  (14,7,13),(15,3,12),(16,12,15)]:
        V[i] = perp(V[j],V[k])
    for u,v in combinations(V,2):
        perp(u,v)  # Distinct projective points.

    def dot(i,j):
        a,b,c = [mul(mul(x,y),d) for x,y,d in zip(V[i],V[j],D)]
        return add(add(a,b),c)

    for i,j in combinations(range(17,20),2):
        a,b = mul(dot(i,j),dot(i,j))
        c,d = mul(dot(i,i),dot(j,j))
        print(i,j,'squared cosine',Fraction(a*c-5*b*d,c*c-5*d*d),
              '+ sqrt(5) *',Fraction(b*c-a*d,c*c-5*d*d))
    return [{j for j in range(21) if dot(i,j) == (0,0)} for i in range(21)]


def examples():
    check_four()
    a = [{j for j,y in enumerate(INTEGER) if sum(u*v for u,v in zip(x,y)) == 0}
         for x in INTEGER]
    for name,adj,extra in [('A',a,(14,19)),('B',golden(),(2,14))]:
        g = labelled(name)
        sixteen.join(g,*extra)
        assert [sum(1<<j for j in v) for v in adj] == g
        counts = type_counts([v-{20} for v in adj[:20]],[17,18,19])
        print(name, sorted(counts.items()))
        if name == 'A':
            assert all(k[:2] != '00' for k in counts)
        else:
            assert len(counts) == 7 and '000' not in counts


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    examples()
    if len(sys.argv)>1:
        verify_cases(sys.argv[1:])
