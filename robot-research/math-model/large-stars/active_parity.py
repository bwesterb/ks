"""057zzc. Exact parity test at a pole."""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from projection_gram import gram, gauss, minors, mul, subtract, primitive

HERE = Path(__file__).resolve().parent


def enter(base, v):
    for k in sorted(base,reverse=True):
        if k in v:
            v = subtract(v,base[k],k)
    if not v:
        return
    v = primitive(v)
    p = max(v)
    for k,w in base.items():
        if p in w:
            base[k] = subtract(w,v,p)
    base[p] = v


def quartic(r,G):
    base = gauss(minors(G))
    scale = (0,0,0,0)
    done = set()
    while scale not in base:
        count = len(base)
        for p,w in list(base.items()):
            if p[0] or p in done:
                continue
            # The entire row is divisible by the scale. Divide
            # it out, then multiply by each other parameter.
            assert all(k[0] == 0 for k in w)
            u = {k[1:]:v for k,v in w.items()}
            for i in range(1,r):
                enter(base,mul(u,{(i,):1}))
            done.add(p)
        if count == len(base):
            return None
    return 'divide' if done else 'minors'


def test(n,k,g):
    edges = [(x,y) for x,y in combinations(range(n),2) if g[x] >> y & 1]
    ctx = [(2*i,2*i+1) for i in range(k)]
    ctx.extend(t for t in combinations(range(n),3)
               if all(g[x] >> y & 1 for x,y in combinations(t,2)))
    assert len(ctx) % 2 == 1
    assert all(sum(i in c for c in ctx) in (2,4,6,8,10) for i in range(n))
    assert sorted(e for t in ctx for e in combinations(t,2)) == edges
    r,G,dot = gram(n,ctx,edges)
    scale = dot(-1,-1)
    if not scale:
        return 'scale'
    assert list(scale) == [(0,)]
    if not all(dot(i,i) for i in range(n)):
        return 'diagonal'
    return quartic(r,G) if r <= 6 else None


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    lo,hi = tuple(map(int,sys.argv[1:])) or (1,20)
    from eleven_active import sixteen
    with tempfile.TemporaryDirectory() as d:
        compiler = [os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20']
        gen,exe = Path(d)/'gen', Path(d)/'filter'
        subprocess.run(compiler+[HERE/'active_parity.cpp','-o',gen],check=True)
        subprocess.run(compiler+['-DKS_WIDE_INTERVALS',sixteen.HERE/'filter.cpp',
                                 '-o',exe],check=True)
        rows = subprocess.check_output([gen,str(lo),str(hi)],text=True).splitlines()
        stats = Counter()
        for i,row in enumerate(rows):
            n,k,*g = map(int,row.split())
            assert n == len(g) and lo <= n <= hi
            result = test(n,k,g)
            if result is None:
                if sixteen.survivors(exe,[sixteen.augment(g,k)],1):
                    print('unresolved',i,row,flush=True)
                    result = 'unknown'
                else:
                    result = 'interval'
            stats[n,k,result] += 1
        for n,k in sorted({(n,k) for n,k,_ in stats}):
            labels = ['scale','diagonal','minors','divide','interval','unknown']
            counts = [stats[n,k,z] for z in labels]
            print(n,k,sum(counts),*counts,flush=True)
        assert not any(z == 'unknown' for n,k,z in stats)


if __name__ == '__main__':
    main()
