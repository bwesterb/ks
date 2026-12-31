"""056bp34. Exact supports and slot coordinates for the two extreme eights."""
from collections import Counter
from itertools import combinations, product
import sys
from eight_extreme import geometry, dot, normal

MOD=1000000007


def model(which):
    G,A=geometry(which)
    adj=[{i for i,y in enumerate(A) if not dot(G,x,y)} for x in A]
    triples=[t for t in combinations(range(24),3)
             if all(i in adj[j] for i,j in combinations(t,2))]
    assert len(triples)==11
    palette=[]
    for row in product(range(3),repeat=8):
        c={3*i+q for i,q in enumerate(row)}
        if all(adj[i].isdisjoint(c) for i in c) and all(not c.isdisjoint(t) for t in triples):
            palette.append(c)

    return G,A,adj,palette


def generate(which):
    G,A,adj,palette=model(which)

    def support(x):
        return tuple(j for j,p in enumerate(A) if not dot(G,x,p))

    own={support(x):i for i,x in enumerate(A)}
    poles={support(p):p for x,y in combinations(A,2) for p in [normal(G,x,y)]}
    ready={t:sum(1<<j for j,c in enumerate(palette) if c.isdisjoint(t))
           for t in [(),*((i,) for i in range(24)),*poles]}

    def count(t):
        return sum(s in own for s in t)

    def rank(t):
        return count(t)==0,sum(ready[s].bit_count() for s in t),t

    zero=(0,0,0)
    fam={}

    def fixed(x):
        return (x,zero,0)

    def add(t):
        k=tuple(sorted(t))
        assert k not in fam
        fam[k]=[fixed(poles.get(h,zero)) for h in k]

    # At most two singleton supports.
    add(((),(),()))
    for i in range(24):
        add(((),(),(i,)))
        for j in range(i):
            if dot(G,A[i],A[j]):
                add(((),(i,),(j,)))
    # One multiple support and no other determining target.
    for t,p in poles.items():
        h=(own[t],) if t in own else ()
        add((t,h,h))

    # A multiple support determines a ray. One more old target
    # distinct from that ray determines the whole basis.
    for p in poles.values():
        for q in A:
            if q==p:
                continue
            u=normal(G,p,q)
            F=p,u,normal(G,p,u)
            t=tuple(support(x) for x in F)
            k=tuple(sorted(t))
            if count(k)==3:
                continue
            assert len(set(t))==3
            f=[fixed(x) for _,x in sorted(zip(t,F))]
            assert k not in fam or fam[k]==f
            fam[k]=f

    # Three singleton supports. Use a bilinear cross product.
    def cross(p,q):
        b=tuple(x*y for x,y in zip(G,p))
        c=tuple(x*y for x,y in zip(G,q))
        return tuple(b[i]*c[j]-b[j]*c[i] for i,j in ((1,2),(2,0),(0,1)))

    def comb(k,x,l,y):
        return tuple(k*a+l*b for a,b in zip(x,y))

    for ids in combinations(range(24),3):
        p,q,r=(A[i] for i in ids)
        if not (dot(G,p,q) and dot(G,q,r) and dot(G,r,p)):
            continue
        v=cross(p,q)
        w=cross(p,v)
        a=-dot(G,v,v)*dot(G,q,r)
        b=dot(G,w,q)*dot(G,v,r)
        c=dot(G,w,q)*dot(G,w,r)-dot(G,w,w)*dot(G,q,r)
        d=b*b-4*a*c
        assert a
        if d<0:
            continue
        x=comb(-b,v,2*a,w)
        y=cross(x,q)
        s=cross(v,q)
        z=comb(1,cross(x,y),d,cross(v,s))
        t=comb(1,cross(v,y),1,cross(x,s))
        k=tuple((i,) for i in ids)
        assert k not in fam
        fam[k]=[(x,v,d),(y,s,d),(z,t,d)]

    def mask(s):
        return sum(1<<j for j in s)

    print(len(palette),len(fam),*G)
    print(which,len(palette),len(fam),len(poles),Counter(map(count,fam)),file=sys.stderr)
    for k in sorted(fam,key=rank):
        line=[]
        for s,(x,y,d) in zip(k,fam[k]):
            banned=set().union(*(adj[i] for i in s))
            line.extend([ready[s],1<<own[s] if s in own else 0,mask(s),mask(banned)])
            line.extend(v%MOD for v in (*x,*y,d))
        print(*line)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    which=int(sys.argv[1])
    assert which in (0,1)
    generate(which)
