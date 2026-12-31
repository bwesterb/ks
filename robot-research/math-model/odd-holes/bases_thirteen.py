"""Generate all T-base structures with r<=4, excluding prescribed short cycles."""
from functools import lru_cache
from itertools import combinations
import sys


def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u


def key(t, rays):
    # The graph on bases determines all shared rays as maximal cliques.
    g = [0]*t
    for m in rays:
        for i in bits(m):
            g[i] |= m ^ (1<<i)

    def visit(parts):
        while True:
            new = []
            for part in parts:
                groups = {}
                for i in bits(part):
                    sig = tuple((g[i]&x).bit_count() for x in parts)
                    groups[sig] = groups.get(sig,0) | 1<<i
                new.extend(groups[s] for s in sorted(groups))
            if len(new)==len(parts):
                break
            parts = new
        if len(parts)==t:
            return tuple(sum(1<<j for j,v in enumerate(parts)
                             if g[u.bit_length()-1]&v) for u in parts)
        i = min((m.bit_count(),i)for i,m in enumerate(parts) if m.bit_count()>1)[1]
        candidates = []
        for u in bits(parts[i]):
            if any(not (g[u]^g[v]) & ~(1<<u | 1<<v) for v in candidates):
                continue
            candidates.append(u)
        return min(visit(parts[:i]+[1<<u,parts[i]^(1<<u)]+parts[i+1:]) for u in candidates)
    return visit([(1<<t)-1])


def augment(t,rays,rmax,girth):
    available = sum(1<<i for i in range(t) if sum((m>>i)&1 for m in rays)<3)
    forbidden = []
    for i in range(t):
        m = 1<<i
        for _ in range(girth-2):
            orig = m
            for x in rays:
                if x&orig:
                    m |= x
        forbidden.append(m)
    for i in bits(available):
        yield t+1,rays+(1<<i | 1<<t,)
        for j in bits(available & ~forbidden[i]):
            if j<i:
                yield t,rays+(1<<i | 1<<j,)
    for j,x in enumerate(rays):
        if x.bit_count()<rmax:
            for i in bits(available | 1<<t):
                if i==t or not forbidden[i]&x:
                    yield t+(i==t),rays[:j]+(x|1<<i,)+rays[j+1:]


@lru_cache(None)
def connected(w,rmax,girth):
    if not w:
        return ((1,()),)
    out={}
    for t,rays in connected(w-1,rmax,girth):
        for size,Y in augment(t,rays,rmax,girth):
            out.setdefault(key(size,Y),(size,Y))
    print('connected',w,len(out),file=sys.stderr,flush=True)
    return tuple(out.values())


def families(n,T,rmax,girth):
    w = 3*T-n
    groups = [connected(i,rmax,girth)for i in range(w+1)]

    def rec(left,t,rays,mink=1,minindex=0):
        if left==0:
            yield rays
            return
        for k in range(mink,left+1):
            for i in range(minindex if k==mink else 0,len(groups[k])):
                size,next_rays = groups[k][i]
                if t+size<=T:
                    yield from rec(left-k,t+size,rays+tuple(x<<t for x in next_rays),k,i)
    return rec(w,0,())


def show(n,T,rmax,girth):
    counts={}
    for rays in families(n,T,rmax,girth):
        k=max(x.bit_count()for x in rays)
        counts[k]=counts.get(k,0)+1
        v=len(rays)
        out=[]
        for i in range(T):
            b=[j for j,x in enumerate(rays)if x&(1<<i)]
            while len(b)<3:
                b.append(v)
                v+=1
            out.append(','.join(map(str,b)))
        assert v==n
        print(' '.join(out))
    print(n,T,counts,file=sys.stderr)


if __name__ == '__main__':
    show(*map(int,sys.argv[1:]))
