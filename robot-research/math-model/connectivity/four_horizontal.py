"""Two labels at order 20 and a forced one at order 23.

The order-18 input is the full set of logs used by eighteen.py.
"""
import argparse
from itertools import combinations
import os
from pathlib import Path
import subprocess
import tempfile

import smaller_components as sc
import integer_zero
import seventeen
import sixteen
from verify import isomorphic


def active_data(g,n):
    active = [x & ((1<<n)-1) for x in g[:n]]
    P = [x & ((1<<n)-1) for x in g[n:-1]]
    assert all(t.bit_count() == 2 for t in P)
    assert sum(P).bit_count() == 2*len(P)
    assert all(all(active[x]&t for x in range(n) if t>>x&1) for t in P)
    return active,P


def assignments(g,P,k,p):
    """First 2p horizontal labels in perpendicular pairs. Group retained pairs."""
    H = [0]*k
    near = [0]*k
    for t in P:
        x,y = (i for i in range(len(g)) if t>>i&1)
        assert not g[x]&g[y]

    def visit(i):
        if i == len(P):
            yield H.copy()
            return
        t = P[i]
        x,y = (z for z in range(len(g)) if t>>z&1)
        adjacent = g[x]|g[y]
        for j in range(k):
            # Two pairs with a common normal have disjoint neighbourhoods.
            if adjacent & near[j]:
                continue
            if j < 2*p:
                if adjacent & H[j^1]:
                    continue
                if j%2 and not H[j-1]:
                    continue
                if j%2 == 0 and j >= 2 and not H[j-2]:
                    continue
            elif j > 2*p and not H[j-1]:
                continue
            near[j] |= adjacent
            H[j] |= t
            yield from visit(i+1)
            near[j] ^= adjacent
            H[j] ^= t
    yield from visit(0)


def with_labels(g,H,p,state=True):
    n = len(g)
    q = g+[0]*(len(H)+int(state))
    for i,t in enumerate(H):
        for j in range(n):
            if t>>j&1:
                sixteen.join(q,n+i,j)
        if state:
            sixteen.join(q,n+i,len(q)-1)
    for i in range(p):
        sixteen.join(q,n+2*i,n+2*i+1)
    return q


def two_labels(exe,graphs):
    # The last vertex of each graph in the isomorphism test is a marker
    # attached to just the two terminals, not a geometric ray.
    rays = integer_zero.R[:20]
    target = [sum(1<<j for j,y in enumerate(rays)
                  if sum(a*b for a,b in zip(x,y)) == 0) for x in rays]+[0]
    for j in (17,18):
        sixteen.join(target,j,20)
    G = []
    for q in graphs:
        g,P = active_data(q,18)
        for H in assignments(g,P,2,0):
            if all(H):
                G.append(with_labels(g,H,0,state=False))
    left = sixteen.survivors(exe,G,1)
    print('two-label assignments',len(G),'survivors',len(left),flush=True)
    assert left
    for g in left:
        h = g+[0]
        for j in (18,19):
            sixteen.join(h,j,20)
        assert isomorphic(h,target)


def four_labels(exe,graphs,n,p):
    G = []
    for q in graphs:
        g,P = active_data(q,n)
        for H in assignments(g,P,4,p):
            if sum(bool(t) for t in H) >= 3:
                G.append(with_labels(g,H,p))
    left = sixteen.survivors(exe,G,34)
    print(n,'active,',p,'horizontal pairs,',len(G),'assignments,',len(left),'left',
          flush=True)
    return left


def possible(g,x,y,old):
    """Try a missing edge. The active triangles within old are complete."""
    if y < old and g[x]&g[y]&((1<<old)-1):
        return False
    return not any(g[x]>>i&1 and g[i]&g[y] for i in range(len(g)))


def plus_one(g):
    h = [0]*23
    for i,j in combinations(range(22),2):
        if g[i]>>j&1:
            sixteen.join(h,i+int(i>=17),j+int(j>=17))
    for x,y in combinations([*range(17),*range(18,22)],2):
        if x >= 17 or h[x]&h[y]:
            continue
        if not h[x]>>y&1 and not possible(h,x,y,17):
            continue
        q = h.copy()
        for i,j in combinations((x,y,17),2):
            sixteen.join(q,i,j)
        yield q


def support(g,p):
    adj = [{j for j in range(23) if row>>j&1} for row in g]
    T = sc.triangles(adj)

    def works(S):
        for t in T:
            if not t&S:
                return any(x<18 and not adj[x]&S and works(S|{x}) for x in t)
        return True

    for m in range(16):
        if all((m>>(2*i)&3) in (1,2) for i in range(p)):
            chosen = {18+i for i in range(4) if m>>i&1}
            if works(chosen):
                yield m


def check_extensions(exe,graphs,old,p):
    tests = []
    positions = []
    for i,g in enumerate(graphs):
        for x,y in combinations(range(22),2):
            if x>=18 or g[x]>>y&1 or not possible(g,x,y,old):
                continue
            q = g.copy()
            sixteen.join(q,x,y)
            tests.append(q)
            positions.append((i,x,y))
    left = set(map(tuple,sixteen.survivors(exe,tests,1)))
    extended = [g.copy() for g in graphs]
    for q,(i,x,y) in zip(tests,positions):
        if tuple(q) in left:
            sixteen.join(extended[i],x,y)
    for q in extended:
        masks = list(support(q,p))
        assert all(any(not m>>j&1 for m in masks) for j in range(4)), (q,masks)
    print('extensions',len(graphs),'extra-edge tests',len(tests),'left',len(left),
          flush=True)


def verify(exe,order17,order18):
    two_labels(exe,order18)
    for p in (1,2):
        G = four_labels(exe,order17,17,p)
        extra = [q for g in G for q in plus_one(g)]
        left = sixteen.survivors(exe,extra,34)
        print('one more active',len(extra),'left',len(left),flush=True)
        check_extensions(exe,left,17,p)
        G = four_labels(exe,order18,18,p)
        check_extensions(exe,G,18,p)


def order17_graphs(exe,paths):
    counts,graphs = seventeen.read(paths)
    assert counts == [776579,1477789357,133530797,28323801,16765]
    representatives = {}
    for g in graphs:
        representatives.setdefault(seventeen.relabel(g),g)
    assert len(representatives) == 1386
    left = sixteen.survivors(exe,list(representatives.values()),34)
    assert len(left) == 57
    return left


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    import eighteen
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seventeen',nargs='+',required=True)
    parser.add_argument('--eighteen',nargs=6,required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as t:
        exe = Path(t)/'filter'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',
                        sc.ROOT/'active-extension'/'filter.cpp','-o',exe],check=True)
        order17 = order17_graphs(exe,args.seventeen)
        order18 = eighteen.representatives(exe,args.eighteen)
        verify(exe,order17,order18)


if __name__ == '__main__':
    main()
