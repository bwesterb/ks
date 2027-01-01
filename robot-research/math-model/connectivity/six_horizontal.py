"""051u. Test every horizontal label at a pole of degree six on 25 rays."""
import argparse
from itertools import combinations
import os
from pathlib import Path
import subprocess
import tempfile

import four_horizontal as fh
import sixteen
from smaller_components import ROOT, triangles


def label_sets(graphs,n,p):
    for q in graphs:
        g,P = fh.active_data(q,n)
        for H in fh.assignments(g,P,6,p):
            if sum(bool(t) for t in H) >= 3:
                yield fh.with_labels(g,H,p)


def plus_one(g):
    """Place the last active vertex 17 in a base avoiding the pole."""
    h = [0]*25
    for i,j in combinations(range(24),2):
        if g[i]>>j&1:
            sixteen.join(h,i+int(i>=17),j+int(j>=17))
    for x,y in combinations([*range(17),*range(18,24)],2):
        if x>=17 or h[x]&h[y]:
            continue
        if not h[x]>>y&1 and not fh.possible(h,x,y,17):
            continue
        q = h.copy()
        for i,j in combinations((x,y,17),2):
            sixteen.join(q,i,j)
        yield q


def works(g,p):
    adj = [{j for j in range(25) if row>>j&1} for row in g]
    T = triangles(adj)

    def visit(S):
        for t in T:
            if not t&S:
                return any(x<18 and not adj[x]&S and visit(S|{x}) for x in t)
        return True

    common = 63
    for m in range(64):
        if all((m>>(2*i)&3) in (1,2) for i in range(p)):
            chosen = {18+i for i in range(6) if m>>i&1}
            if visit(chosen):
                common &= m
                if not common:
                    return True
    return False


def split(g,E,old,p,stats):
    stats[0] += 1
    top = g.copy()
    for x,y in E:
        sixteen.join(top,x,y)
    # All active and horizontal rays must be covered by bases.
    # An uncovered proposed one could simply be given zero.
    # Deleting any other uncovered ray leaves v with at least five neighbours.
    if any(not any((top[y]&top[x]) for y in range(25) if top[x]>>y&1) for x in range(24)):
        return
    if works(top,p):
        return
    if not E:
        yield g
        return

    def branch(e):
        u = g.copy()
        sixteen.join(u,*e)
        keep = [f for f in E if f != e and fh.possible(u,*f,old)]
        return len(keep),e,keep,u

    _,pivot,R,u = min(map(branch,E))
    yield from split(g,[a for a in E if a!=pivot],old,p,stats)
    yield from split(u,R,old,p,stats)


def check(exe,G,n,p):
    Q = []
    pos = []
    for i,g in enumerate(G):
        for x,y in combinations(range(24),2):
            if x>=18 or g[x]>>y&1 or not fh.possible(g,x,y,n):
                continue
            q = g.copy()
            sixteen.join(q,x,y)
            Q.append(q)
            pos.append((i,x,y))
    left = set(map(tuple,sixteen.survivors(exe,Q,1)))
    E = [[] for _ in G]
    for q,(i,x,y) in zip(Q,pos):
        if tuple(q) in left:
            E[i].append((x,y))
    print('extras',len(Q),'left',sum(map(len,E)),flush=True)
    stats = [0]
    failed = [u for g,e in zip(G,E) for u in split(g,e,n,p,stats)]
    print('nodes',stats[0],'failed',len(failed),flush=True)
    if failed:
        left = sixteen.survivors(exe,failed,34)
        print('unresolved',len(left),left[:1],flush=True)
        assert not left


def verify(exe,old,graphs18):
    import eighteen
    G16 = list(eighteen.extend16())
    assert len(G16) == 185
    G16 = sixteen.survivors(exe,G16,1)
    assert len(G16) == 104
    for n,graphs in [(18,graphs18),(17,old),(16,G16)]:
        for p in (1,2,3,0):
            if n == 16 and p >= 2:
                continue
            original = 18 if n == 16 else n
            X = list(label_sets(graphs,original,p))
            G = sixteen.survivors(exe,X,1)
            print(n,'active',p,'pairs',len(X),'assignments',len(G),'left',flush=True)
            if n==17:
                X = [u for g in G for u in plus_one(g)]
                G = sixteen.survivors(exe,X,1)
                print('new bases',len(X),'left',len(G),flush=True)
            for i in range(0,len(G),500):
                check(exe,G[i:i+500],original,p)


def main():
    if not __debug__:
        raise SystemExit('Enable assertions')
    import companions
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seventeen', nargs='+', required=True, type=Path)
    parser.add_argument('--eighteen', nargs=6, required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as t:
        exe = Path(t)/'filter'
        subprocess.run([os.environ.get('CXX','g++'), '-O3', '-std=c++20',
                        ROOT/'active-extension'/'filter.cpp', '-o',exe],check=True)
        old = fh.order17_graphs(exe,args.seventeen)
        graphs = companions.residual(exe,companions.read(args.eighteen))
        verify(exe,old,graphs)


if __name__ == '__main__':
    main()
