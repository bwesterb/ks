"""Exact example checks for 082b. Python 3, no dependencies."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'holonomy'))
from pentagons import read, mul, product, seeds


def frames(name):
    if name=='cubic':
        rays = [v[-i:]+v[:-i] for v in seeds.values() for i in range(3)]
        multiply = product
    else:
        rays = read(name+'.txt')[0]
        multiply = mul

    def right(x,y):
        return not any(map(sum,zip(*(multiply(a,b) for a,b in zip(x,y)))))

    g = [{j for j,y in enumerate(rays) if right(x,y)} for x in rays]
    rows = sorted({tuple(sorted({i,j}|(g[i]&g[j])))
                   for i in range(len(rays)) for j in g[i]})
    assert all(2<=len(f)<=3 for f in rows)
    return len(g),[f for f in rows if len(f)==3],[f for f in rows if len(f)==2]


def echelon(rows):
    pivots = {}
    for w in rows:
        while w:
            p = w.bit_length()-1
            if p not in pivots:
                pivots[p] = w
                break
            w ^= pivots[p]
    return pivots


def labels(n,bases):
    pivots = echelon(sum(1<<i for i in B) for B in bases)
    ans = []
    d = 0
    for i in range(n):
        if i not in pivots:
            ans.append(1<<d)
            d += 1
        else:
            t = 0
            for j,u in enumerate(ans):
                if (pivots[i]>>j)&1:
                    t ^= u
            ans.append(t)
    return d,ans


def analyse(name):
    n,bases,extras = frames(name)
    d,tag = labels(n,bases)
    F = bases+extras
    assert all(tag[x]^tag[y]==tag[z] for x,y,z in bases)
    # First two bits determine the entire symbol at any site.
    lo = [sum(1<<i for i,f in enumerate(F) if (tag[f[0]]>>j)&1) for j in range(d)]
    hi = [sum(1<<i for i,f in enumerate(F) if (tag[f[1]]>>j)&1) for j in range(d)]
    all_sites = (1<<len(F))-1
    sites = Counter()
    a = b = 0
    least = len(F)
    for t in range(1<<d):
        if t:
            i = (t&-t).bit_length()-1
            a ^= lo[i]
            b ^= hi[i]
        holes = all_sites^(a|b)
        assert holes
        least = min(least,holes.bit_count())
        if not holes&(holes-1):
            sites[holes.bit_length()-1] += 1
    assert least==1
    R = {x for e in extras for x in e}&{x for B in bases for x in B}
    cut = len(echelon(tag[x] for x in R))
    print(name, n,len(bases),len(extras),d,len(set(tag)-{0}),len(R),cut,flush=True)
    for r in (3,2):
        counts = [sites[i] for i,f in enumerate(F) if len(f)==r]
        print('  size',r,'one-hole words',sum(counts),'sites',sum(t>0 for t in counts),
              'min/max',min(counts),max(counts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for name in ('ck31','peres33','cubic'):
        analyse(name)
