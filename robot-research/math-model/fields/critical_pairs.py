"""Exact angular tests for 049zzg. Work in the cubic field of 049zzd."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from critical_fifteen import plastic, dual, cross, sub, mul, O, zero


def inner(u,v):
    a,b,c=(mul(x,y) for x,y in zip(dual(u),v))
    return tuple(i+j+k for i,j,k in zip(a,b,c))


def normal(u,v):
    return cross(dual(u),dual(v))


def cosine(u,v):
    d=inner(u,v)
    return mul(d,d),mul(inner(u,u),inner(v,v))


def rational(c):
    a,b=c
    i=next(i for i,v in enumerate(b) if v)
    r=Fraction(a[i],b[i])
    return r if all(x==r*y for x,y in zip(a,b)) else None


def equal(c,d):
    return mul(c[0],d[1])==mul(c[1],d[0])


def main():
    B=plastic()
    old=range(15)
    free={3,4,7,8,10,12}
    normals=[]
    neighbours=[]
    edges=[]
    for i,j in combinations(old,2):
        x=normal(B[i],B[j])
        if any(cross(x,b)==zero for b in B):continue
        assert {k for k in old if inner(x,B[k])==O}=={i,j}
        if inner(B[i],B[j])==O:
            edges.append((i,j))
        else:
            normals.append(x)
            neighbours.append((i,j))
    assert len(normals)==16 and len(edges)==15
    P=B+[normal(B[i],B[j]) for i,j in edges]
    indices=range(30)
    terms=range(15,30)
    A={(i,j):cosine(x,y) for i,x in enumerate(P) for j,y in enumerate(P)}
    assert all(rational(A[i,j]) in (None,0,Fraction(1,2))
               for i,j in combinations(indices,2))
    assert all(rational(A[i,j]) in (None,0) for i,j in combinations(terms,2))
    T=[(i,j) for i,j in combinations(terms,2) if rational(A[i,j])==0]
    assert len(T)==2
    projections=normals+[normal(x,B[i]) for x,I in zip(normals,neighbours) for i in I]
    W={Fraction(x,36) for x in (4,8,32,1,16,25)}
    assert all(rational(cosine(u,v)) not in W for u in P for v in projections)
    covers=[{i}&free for i in old]+[set(e)&free for e in edges]
    for i,j in T+[(j,i) for i,j in T]:
        missing=free-covers[i]-covers[j]
        assert len(missing)==3
        for k in missing:
            a,b=A[i,k]
            c,d=A[j,k]
            r=mul(a,d)
            s=mul(sub(b,a),d)
            t=mul(b,c)
            # 9*a/b + 8*c/d - 8 = (r - 8*s + 8*t)/(b*d).
            assert any(q+8*(u-v) for q,u,v in zip(r,t,s))
    print("15 terminals, two perpendicular pairs, 48 projection tests per position")

    candidates=[(i,j) for i in indices for j in indices
                if (i<15)!=(j<15) and covers[i]]
    adj=[]
    for k,(i,j) in enumerate(candidates):
        adj.append({l for l,(a,b) in enumerate(candidates) if l>k
                    and a!=i and b!=j and equal(A[i,a],A[j,b])})
    counts=Counter()
    def visit(choices,hit,size):
        counts[size]+=1
        assert len(hit)<=3
        for k in choices:
            visit(choices&adj[k],hit|covers[candidates[k][0]],size+1)
    visit(set(range(len(candidates))),set(),0)
    print("compatible subsets",sorted(counts.items()))


if __name__=="__main__":
    main()
