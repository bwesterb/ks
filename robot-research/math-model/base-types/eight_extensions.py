"""056bp35. All extensions of the two extreme eights by up to seven rays."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import subprocess
import sys
import tempfile
from eight_plus_four import model
from eight_extreme import dot, normal


def bits(m):
    while m:
        yield (m&-m).bit_length()-1
        m&=m-1


def images(g):
    n=len(g)
    deg=[x.bit_count() for x in g]
    sig=[(x.bit_count(),tuple(sorted(deg[i] for i in bits(x)))) for x in g]
    groups=[[i for i in range(n) if sig[i]==z] for z in sorted(set(sig))]
    for x in product(*(permutations(r) for r in groups)):
        p=sum(x,())
        yield tuple(sum(1<<j for j,y in enumerate(p) if g[v]>>y&1) for v in p),p


def graphs(n):
    if n==0:
        yield ()
        return
    seen=set()
    for g in graphs(n-1):
        for s in range(1<<(n-1)):
            if any(g[i]&g[j] for i,j in combinations(bits(s),2)):
                continue
            h=tuple(x|((s>>i&1)<<(n-1)) for i,x in enumerate(g))+(s,)
            u=min(y for y,p in images(h))
            if u not in seen:
                seen.add(u)
                yield u


def types(g):
    n=len(g)
    autom=[p for h,p in images(g) if g==h]
    assert autom
    edges=[(i,j) for j in range(n) for i in bits(g[j]&((1<<j)-1))]
    triangles={(g[i]&g[j])|(1<<i)|(1<<j) for i,j in edges if g[i]&g[j]}
    cand=[(i,j) for i,j in edges if not g[i]&g[j]]
    involved=sum(1<<i for i in range(n) if any(t>>i&1 for t in triangles))
    for a in range(1<<n):
        if any(g[i]&a for i in bits(a)):
            continue
        if sum(not g[i] for i in bits(a))>2:
            continue
        if any(not g[i] for i in bits((1<<n)-1-a)):
            continue
        perms=[]
        for p in autom:
            y=sum(1<<i for i,j in enumerate(p) if a>>j&1)
            if y<a:
                break
            if y==a:
                perms.append(p)
        else:
            for z in range(1<<len(cand)):
                if a.bit_count()+len(triangles)+z.bit_count()<5:
                    continue
                m=[0]*n
                for k in bits(z):
                    i,j=cand[k]
                    m[i]|=1<<j
                    m[j]|=1<<i
                if any(m[i].bit_count()>3 for i in range(n)):
                    continue
                if any(m[i].bit_count()>1 for i in bits(a)):
                    continue
                if sum(bool(m[i]) or not g[i] for i in bits(a))>2:
                    continue
                if any(not m[i] and not ((involved|a)>>i&1) for i in range(n)):
                    continue
                d=a|sum(1<<i for i in range(n) if g[i].bit_count()<2 or m[i].bit_count()>1)
                if any(t&~d==0 for t in triangles):
                    continue
                m=tuple(m)
                if any(tuple(sum(1<<j for j,y in enumerate(p) if m[v]>>y&1)
                             for v in p)<m for p in perms):
                    continue
                yield n,*g,*m,a


class Data:
    def __init__(self,which):
        G,A,adj,palette=model(which)
        self.G=G
        self.A=A
        self.adj=adj
        self.palette=palette
        D={self.support(p):p for x,y in combinations(A,2)
           for p in [normal(G,x,y)] if p not in A}
        self.D=D
        self.points=A+list(D.values())
        self.sets=[(i,) for i in range(24)]+list(D)
        anchors={}
        for t in D:
            edges=[e for e in combinations(t,2) if e[0] in adj[e[1]]]
            assert len(edges)<=1 and len(t)<=3
            if edges:
                anchors[t]=edges[0]
        self.anchors=anchors
        assert sum(len(t)>2 for t in anchors)<=2
        graph={t:{s for s in D if not dot(G,D[t],D[s])} for t in D}
        for t in D:
            for s in graph[t]:
                assert not graph[s]&graph[t]
                assert t not in anchors or s not in anchors
        print(which,len(palette),len(D),sum(map(len,graph.values()))//2,
              sorted(Counter((len(t),int(t in anchors)) for t in D).items()))

    def support(self,x):
        return tuple(j for j,p in enumerate(self.A) if not dot(self.G,x,p))

    def write(self,f):
        def mask(s):
            return sum(1<<j for j in s)
        print(len(self.palette),len(self.D),file=f)
        print(*map(mask,self.adj),file=f)
        print(*map(mask,self.palette),file=f)
        for t in self.D:
            print(mask(t),mask(self.anchors.get(t,())),file=f)
        for p in self.D.values():
            print(*(int(not dot(self.G,p,q)) for q in self.D.values()),file=f)
        for p in self.D.values():
            print(*(int(normal(self.G,p,q) not in self.points) for q in self.A),file=f)

    def close(self,row):
        n,*data=map(int,row.split())
        assert len(data)==2*n
        g=data[:n]
        u=[self.points[i] if 24<=i<120 else None for i in data[n:]]
        t=[self.sets[i] if i<120 else () for i in data[n:]]
        while True:
            changed=False
            for i,x in enumerate(u):
                known=[self.A[j] for j in t[i]]+[u[j] for j in bits(g[i]) if u[j]]
                if x is None and len(known)>=2:
                    if known[0]==known[1]:
                        return 'equality'
                    u[i]=x=normal(self.G,known[0],known[1])
                    changed=True
                if not x:
                    continue
                if x in self.A or u.count(x)>1:
                    return 'equality'
                if any(dot(self.G,x,p) for p in known):
                    return 'dot'
                if self.support(x)!=t[i]:
                    return 'support'
                if any(i!=j and y and (not dot(self.G,x,y))!=bool(g[i]>>j&1)
                       for j,y in enumerate(u)):
                    return 'edge'
            if not changed:
                raise AssertionError(row)


def main(exe):
    cases=[]
    for n in range(1,8):
        gg=list(graphs(n))
        rows=[r for g in gg for r in types(g)]
        print(n,len(gg),len(rows))
        cases.extend(rows)
    assert len(cases)==6705
    for which in (0,1):
        data=Data(which)
        with tempfile.TemporaryFile(mode='w+') as f:
            data.write(f)
            for row in cases:
                print(*row,file=f)
            print(0,file=f)
            f.seek(0)
            res=subprocess.run([exe],stdin=f,capture_output=True,text=True,check=True)
        print(res.stderr,end='')
        print(sorted(Counter(data.close(row) for row in res.stdout.splitlines()).items()))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main(Path(sys.argv[1]).resolve())
