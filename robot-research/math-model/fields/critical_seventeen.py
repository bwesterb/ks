"""049zzi. Exact real critical graphs at seventeen and compatibility with Yu–Oh."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import sys
from sympy import Poly, QQ, ZZ, factor_list
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.rings import ring

import two_yu_oh as yy
from critical_sixteen import (
    HERE, X, Y, Z, Model, equations, menus, number, orient, reduce_system,
    starts, uncovered,
)

sys.path.insert(0,str(HERE.parent/'small-cuts'))
from boundary import equivalent

R,z,x,y=ring("z,x,y",ZZ)


# Use eight rounds of colour refinement only to bucket the exact tests.
def colour(g):
    a=tuple(0 for _ in g)
    nbr=[[i for i in range(len(g)) if h>>i&1] for h in g]
    for _ in range(8):
        v=[(a[i],tuple(sorted(a[j]for j in N)))for i,N in enumerate(nbr)]
        t={p:i for i,p in enumerate(sorted(set(v)))}
        b=tuple(map(t.get,v))
        if a==b:break
        a=b
    return tuple(sorted(v)),dict(enumerate(a))


def parse(row):
    n,*data=map(int,row.split())
    assert n in (17,18) and len(data)>=n
    return data[:n],tuple(data[n:])


def distinct(stream):
    seen=defaultdict(list)
    for row in stream:
        g,_=parse(row)
        k,m=colour(g)
        if not any(equivalent(g,m,h,t) for h,t in seen[k]):
            seen[k].append((g,m))
            yield g


def graphs(name,stream):
    ref=list(map(parse,(HERE/name).read_text().splitlines()))
    buckets=defaultdict(list)
    for i,(g,key) in enumerate(ref):
        k,m=colour(g)
        assert not any(equivalent(g,m,h,t) for _,h,t in buckets[k])
        buckets[k].append((i,g,m))
    pending=set(range(len(ref)))
    for row in stream:
        g,_=parse(row)
        k,m=colour(g)
        i=next(i for i,h,t in buckets[k] if equivalent(g,m,h,t))
        pending.discard(i)
    assert not pending
    return ref


def chart(H,key):
    adj=[set(yy.bits(row)) for row in H]
    assert len(key)==4 or (len(key)==5 and key[2] not in adj[key[3]])
    return next(e for e in starts(adj,len(key)-2) if e[0]==key)


def generate(M,G,E,z0):
    if len(E[0])==4:return M.generate(G,E)
    key,steps=E
    O,I=M.K.zero,M.K.one
    V=[None]*len(G)
    a,b,u,w,v=key
    V[a]=(I,O,O)
    V[b]=(O,I,O)
    V[u]=(O,I,I)
    V[v]=(I,O,I)
    V[w]=(O,z0,I)
    for i,j,k,m in steps:
        if V[j]==V[k]:return
        V[i]=M.cross(V[j],V[k])
    if len(set(V))==len(V) and M.graph(V)==G:return V


def models(H,E):
    key,steps=E
    eqs=[e.as_expr() for e in equations(key,steps,(R.zero,R.one,z,x,y))]
    B=reduce_system(eqs,(Z,X,Y) if len(key)>4 else (X,Y))
    if B==[1]:return
    zs=0*X+1
    if len(key)==5:
        assert B[0].diff(Z)==1
        zs=Z-B.pop(0)
    assert len(B)==2
    if B[0].diff(X)==1:
        u,h,v,f=Y,X-B[0],Y,B[1]
    else:
        assert B[1].diff(Y)==1
        u,h,v,f=X,X,Y-B[1],B[0]
    assert set().union(h.free_symbols,v.free_symbols,f.free_symbols)<={u}
    for p,d in factor_list(f)[1]:
        K=MonogenicFiniteExtension(Poly(p,u,domain=QQ))
        x0=K.convert(h)
        y0=K.convert(v)
        z0=K.convert(zs.subs({X:h,Y:v},simultaneous=True))
        if not x0 or not y0 or not z0:continue
        t=number(K,x0,y0)
        if not t:continue
        M=Model(K,x0,y0)
        V=generate(M,H,E,z0)
        if V:yield M,V,t


def dist(x,y):
    return Fraction(yy.dot(x,y)**2,yy.dot(x,x)*yy.dot(y,y))


def joins(A,n,t,menu):
    # A crossing basis identifies a terminal on one side with a ray
    # on the other. Y bodies served this way must be distinct.
    bodies=[v for v in yy.Y if all(v)]
    lab={w:y for y in bodies for w in [y]+[c for c in yy.C if yy.dot(c,y)==0]}
    assert len(lab)==16
    old=(1<<n)-1
    terms=((1<<t)-1)^old
    for (i,j),m in A.items():
        if len(m)!=2:continue
        for u,v,r in menu:
            if r!=-m[1] or (i<n)!=(u in yy.C) or (j<n)!=(v in yy.C):continue
            options=[]
            for w,h in lab.items():
                if h in (lab[u],lab[v]):continue
                zx,zy=dist(u,w),dist(v,w)
                for k in yy.bits(old if w in yy.C else terms):
                    if k==i or k==j:continue
                    if A[tuple(sorted((i,k)))]==(1,-zx) and A[tuple(sorted((j,k)))]==(1,-zy):
                        options.append((w,k))
            if not options:continue
            if n==18 and not any(lab[w]!=lab[y] and x!=z and
                    A[tuple(sorted((x,z)))]==(1,-dist(w,y))
                    for (w,x),(y,z) in combinations(options,2)):
                continue
            yield i,j,u,v


def check(g,V,H,menu):
    n=len(H)
    p,A=g.complete(H,V)
    nj=nm=nd=0
    for a,b,u,v in joins(A,n,len(p),menu):
        nj+=1
        for M,U in orient(g,p,a,b,u,v,n):
            nm+=1
            if len(U)!=len(set(U)):continue
            nd+=1
            f=uncovered(M.graph(U))
            if n==17:assert sum(j<13 for j in f)==2
            else:assert f
    return nj,nm,nd


def main():
    menu=list(menus())
    D=Counter()
    ref=graphs('critical_seventeen.txt',sys.stdin)
    assert len(ref)==210
    for i,(H,key) in enumerate(ref):
        assert len(H)==17
        F=list(models(H,chart(H,key)))
        if not F:continue
        (g,V,t),=F
        assert t==1
        D[g.K.rank]+=1
        print(i,g.K.rank,*check(g,V,H,menu),flush=True)
    print("degrees",sorted(D.items()))


if __name__=="__main__":
    if sys.argv[1:]==["--distinct"]:
        for g in distinct(sys.stdin):print(len(g),*g)
    else:
        main()
