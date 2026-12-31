"""057zze. Three-step projection identities and active parity."""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import tempfile

from active_parity import enter
from projection_gram import add, gauss, gram, mul
from eleven_active import sixteen

HERE = Path(__file__).resolve().parent


def quadrics(n,ctx,edges,dot):
    adj = [set() for _ in range(n)]
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    for t in ctx:
        if len(t) != 3:
            continue
        for i,j in combinations(t,2):
            k, = set(t)-{i,j}
            for u in adj[i]-set(t):
                for v in adj[j]-set(t):
                    yield add(mul(dot(u,v),dot(k,k)),
                              mul(dot(u,k),dot(v,k)),1,-1)


def saturated(r,base,deg):
    scale = (0,)*deg
    done = set()
    while scale not in base:
        count = len(base)
        for p,w in list(base.items()):
            if p[0] or p in done:
                continue
            assert all(k[0] == 0 for k in w)
            u = {k[1:]:v for k,v in w.items()}
            for i in range(1,r):
                enter(base,mul(u,{(i,):1}))
            done.add(p)
        if count == len(base):
            return False
    return True


def test(n,k,g):
    edges = [(x,y) for x,y in combinations(range(n),2) if g[x] >> y & 1]
    ctx = [(2*i,2*i+1) for i in range(k)]
    ctx.extend(t for t in combinations(range(n),3)
               if all(g[x] >> y & 1 for x,y in combinations(t,2)))
    assert len(ctx) % 2 == 1
    assert all(sum(i in c for c in ctx) in range(2,n,2) for i in range(n))
    assert sorted(e for t in ctx for e in combinations(t,2)) == edges
    r,G,dot = gram(n,ctx,edges)
    scale = dot(-1,-1)
    if not scale:
        return 'scale'
    assert list(scale) == [(0,)] and scale[0,] > 0
    if not all(dot(i,i) for i in range(n)):
        return 'diagonal'
    base = gauss(quadrics(n,ctx,edges,dot))
    if saturated(r,base,2):
        return 'quadratic'
    base = gauss(mul(v,{(i,):1}) for v in base.values() for i in range(r))
    if saturated(r,base,3):
        return 'cubic'
    # Multiply a positive diagonal by z^2 and reduce modulo the cubics.
    for i in range(n):
        v = mul(dot(i,i),{(0,0):1})
        for p in sorted(base,reverse=True):
            if p in v:
                assert base[p][p] > 0
                v = add(v,base[p],base[p][p],-v[p])
        if not v or (list(v) == [(0,0,0)] and v[0,0,0] < 0):
            return 'nonpositive'
    return 'unknown'


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as d:
        compiler = [os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20']
        gen,exe = Path(d)/'gen', Path(d)/'filter'
        subprocess.run(compiler+[HERE/'active_parity.cpp','-o',gen],check=True)
        subprocess.run(compiler+['-DKS_WIDE_INTERVALS',sixteen.HERE/'filter.cpp',
                                 '-o',exe],check=True)
        rows = subprocess.check_output([gen,'21','21'],text=True).splitlines()
        stats = Counter()
        for row in rows:
            n,k,*g = map(int,row.split())
            assert n == len(g) == 21
            result = test(n,k,g)
            if result == 'unknown':
                gs = [sixteen.augment(g,k)]
                for depth in (1,8,34):
                    gs = sixteen.survivors(exe,gs,depth)
                    if not gs:
                        result = 'interval'
                        print('order 21 interval proof at depth',depth,flush=True)
                        break
                if gs:
                    print('unresolved',row,flush=True)
            stats[k,result] += 1
        for k in sorted({k for k,_ in stats}):
            labels = ['scale','diagonal','quadratic','cubic','nonpositive','interval','unknown']
            counts = [stats[k,z] for z in labels]
            print(n,k,sum(counts),*counts,flush=True)
        assert not any(z == 'unknown' for k,z in stats)

        # The only higher order with at most fifteen contexts.
        rows = subprocess.check_output([gen,'22','22','1'],text=True).splitlines()
        gs = []
        for row in rows:
            n,k,*g = map(int,row.split())
            assert n == len(g) == 22 and k == 1
            gs.append(sixteen.augment(g,k))
        for depth in (1,8,34):
            gs = sixteen.survivors(exe,gs,depth)
            print('remaining at depth',depth,len(gs),flush=True)
        assert not gs


if __name__ == '__main__':
    main()
