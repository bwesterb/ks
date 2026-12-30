"""Sharp 20-ray threshold for forbidding 00. Supply the order-17 logs of 030c."""
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import smaller_components as sc
import example
import seventeen as s
import sixteen


def example20():
    # r = 1+t^2 = sqrt(2), in the exact arithmetic of 028.
    def z(i):
        return (i,0,0,0)
    a, b = (1,0,1,0), (-1,0,-1,0)
    e,f,k = z(1), z(-1), z(0)
    rays = [
        [e,k,k], [k,b,z(3)], [k,e,k], [b,k,z(3)], [k,k,e], [e,e,k],
        [k,b,e], [k,e,a], [b,k,e], [e,k,a], [f,e,a], [f,e,b],
        [z(-3),f,b], [f,z(-3),b], [a,a,f], [z(-3),z(2),b], [z(-2),z(3),a],
        [k,z(3),a], [z(3),k,a], [e,f,k]]
    adj = example.edges(rays)
    T = sc.triangles(adj)
    assert len(T) == 11 and 17 not in adj[18]

    def visit(chosen,blocked):
        choices = [t-blocked for t in T if t.isdisjoint(chosen)]
        if not choices:
            yield chosen
            return
        for i in min(choices,key=len):
            yield from visit(chosen|{i},blocked|adj[i])

    choices = list(visit(set(),set()))
    assert set.union(*T) == set(range(20))
    assert len(choices) == 20
    assert {(int(17 in c),int(18 in c)) for c in choices} == {(1,0),(0,1),(1,1)}
    adj2 = example.edges(rays+[[b,b,z(3)]])
    assert adj2[20] == {17,18,19}
    print('20 rays, 11 bases, 20 colourings, boundary type {10,01,11}')


def tests(g):
    P = [{x for x in range(17) if s.adjacent(g,h,x)}
         for h in range(17,len(g)-1)]
    a = [{j for j in range(17) if s.adjacent(g,i,j)} for i in range(17)]
    assert all(len(p) == 2 for p in P)
    for m in range(1 << max(0,len(P)-1)):
        H = [set(),set()]
        for i,t in enumerate(P):
            H[m>>i&1].update(t)
        if any(a[x]&a[y] or (y in a[x] and {x,y} not in P)
               for Z in H for x,y in combinations(Z,2)):
            continue
        q = [v & ((1<<17)-1) for v in g[:17]] + [0,0,0]
        for i,L in enumerate(H):
            for j in L | {19}:
                sixteen.join(q,17+i,j)
        yield q


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    example20()
    sc.check_fifteen()
    counts,graphs = s.read(sys.argv[1:])
    assert counts == [776579,1477789357,133530797,28323801,16765]
    representatives = {}
    for g in graphs:
        representatives.setdefault(s.relabel(g),g)
    assert len(representatives) == 1386
    X = [q for g in representatives.values() for q in tests(g)]
    assert len(X) == 98
    with tempfile.TemporaryDirectory() as t:
        exe = Path(t)/'filter'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',
                        sc.ROOT/'active-extension'/'filter.cpp','-o',exe],check=True)
        sc.check_sixteen(exe)
        assert not sixteen.survivors(exe,X,1)
    print('17 active with two horizontal labels, 98 depth-one exclusions')


if __name__ == '__main__':
    main()
