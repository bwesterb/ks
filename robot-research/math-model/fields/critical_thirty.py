"""049zzj. The order-thirty equality cases and the degree-two count."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

from two_yu_oh import Geometry, Y, bits, complete, rotations, symmetry


def example(sign):
    # v = (s,1,2s-3), with s = sign*sqrt(2). Use 2vv^T - (v.v)I.
    # Encode a + b sqrt(2) by (a,b).
    v=((0,sign),(1,0),(-3,2*sign))

    def mul(a,b):
        x,y=a
        r,s=b
        return x*r+2*y*s,x*s+y*r

    sq=[mul(t,t) for t in v]
    L=sum(x for x,y in sq),sum(y for x,y in sq)
    M=tuple(tuple(2*r-(q if i==j else 0)
                  for r,q in zip(mul(v[i],v[j]),L))
            for i in range(3) for j in range(3))
    return Geometry(((1,2),M))


def aligns(g,h):
    if g.field!=h.field:return 0
    return sum({g.norm(tuple(tuple(s*x for x in v[i])
                             for i,s in zip(perm,sign))) for v in g.Z1[:13]}
               ==set(h.Z1[:13]) for perm,sign in symmetry)


def centres(g,V):
    def dot(X,Y):
        return tuple(sum(u) for u in zip(*(g.mul(x,y) for x,y in zip(X,Y))))

    n=[dot(v,v) for v in V]
    C={}
    for i,j in combinations(range(len(V)),2):
        u=dot(V[i],V[j])
        a,b=g.mul(u,u),g.mul(n[i],n[j])
        k=0 if not any(a) else next((d for d in (2,3) if tuple(d*z for z in a)==b),None)
        C[i,j]=C[j,i]=k
    for T in combinations(range(len(V)),3):
        if not all(C[i,j]==0 for i,j in combinations(T,2)):continue
        L=[tuple(C[i,j] for j in T) for i in range(len(V)) if i not in T]
        if L.count((3,3,3))!=4:continue
        if all(L.count(p)==2 for p in set(permutations((0,2,2)))):yield T


def thirty(g):
    g.reduce()
    assert len(g.old)==26 and g.spare==1
    assert [t for t in g.possible if t[0]==1]==[(1,0,0)]
    U=g.uncovered_old
    ids=[Y.index((1,a,1)) for a in (-1,1)]
    assert set(U)=={V[i] for V in (g.Z,g.Z1) for i in ids}
    for V in (g.Z,g.Z1):
        for i in ids:
            assert all(w in V[:13] for w in g.old if g.edge(V[i],w))
    opts=[[g.cross(v,w) for w in g.old if g.edge(v,w)] for v in U]
    assert all(len(L)==3 for L in opts)
    assert len(set().union(*opts))==12
    for C in product(*opts):
        X=g.old+list(C)
        assert not g.uncovered(X)
        assert all(t.bit_count()==2 for t in g.graph(X)[-4:])
        assert len(list(centres(g,X)))==2


def thirtyone(g):
    ans=Counter()

    def test(X,tag):
        assert len(X)==31 and len(set(X))==31
        G=g.graph(X)
        if any(not any(G[j]&h for j in bits(h)) for h in G):return
        d=sum(h.bit_count()==2 for h in G)
        assert d>=3
        ans[tag,d]+=1

    for s,k,t in g.possible:
        W=g.old+[v for j,v in enumerate(g.S) if k>>j&1]
        U=[v for j,v in enumerate(g.uncovered_old) if not t>>j&1]
        opts=[[g.cross(v,w) for w in W if g.edge(v,w)] for v in U]
        for C in product(*opts):
            if len(set(C))!=len(C):continue
            X=W+list(C)
            if s==0:
                test(X,"tight")
                continue
            assert s==1 and k==t==0
            for z in set(complete(g,X))-set(X):test(X+[z],"single")
        if s==1:
            for i,p in enumerate(U):
                for C in product(*(opts[:i]+opts[i+1:])):
                    X=W+list(C)
                    for q in X:
                        if q==p:continue
                        x=g.cross(p,q)
                        y=g.cross(p,x)
                        if x in X or y in X:continue
                        test(X+[x,y],"pair")
    return ans


def main():
    signs=[example(sign) for sign in (-1,1)]
    for h in signs:
        assert aligns(h,h)==2
        thirty(h)
    assert not aligns(*signs)
    print("order 30",2*(81+9)//2)
    rows=Counter()
    for i,L in enumerate(rotations()):
        g=Geometry(L)
        if len(g.old)!=26:continue
        g.reduce()
        if g.spare<0:continue
        g.edge=cache(g.edge)
        if g.spare:
            assert g.spare==1 and g.possible.count((1,0,0))==1
            j,=[j for j,h in enumerate(signs) if aligns(g,h)]
            rows[j]+=1
        else:
            rows[2]+=1
        print("order 31",i,sorted(thirtyone(g).items()))
    assert rows=={0:1,1:1,2:1}


if __name__=="__main__":
    main()
