"""Twelve pairs in the thirteen planes through order 33, see 049x."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import isqrt
import sys

import yu_next as nxt
import yu_quadrants as q
from yu_quadrants import Y, dot, index, rational, y


def roots(a,b,c):
    """Roots of a*s^2+b*s*t+c*t^2, giving d,r,t,z for s=r+z*sqrt(d)."""
    if not a:
        assert b or c
        yield 1,1,0,0
        if b:
            yield 1,-c,b,0
        return
    D=b*b-4*a*c
    if D<0:
        return
    m=isqrt(D)
    if m*m==D:
        for t in {m,-m}:
            yield 1,-b+t,2*a,0
    else:
        while D%(m*m):
            m-=1
        for t in (m,-m):
            yield D//(m*m),-b,2*a,t


def step(p,v):
    # Project each coefficient by a double cross. Consecutive
    # nonperpendicular poles give an injective map of the planes.
    return tuple(y.cross(p,y.cross(p,u)) for u in v)


def paths(p,remaining):
    """From a selection at p generate all paths to a conflict."""
    h=y.perp(p,Y[0] if p[0] else Y[8])
    j=y.perp(p,h)

    def visit(seq,last,vecs):
        a,b=vecs[-1]
        for i in range(len(seq)-2):
            if seq[i]==seq[-1] or not dot(seq[i],seq[-1]):
                continue
            f,g=vecs[i]
            eq=dot(a,f),dot(a,g)+dot(b,f),dot(b,g)
            for d,s,u,z in roots(*eq):
                x=y.field_norm(d,(y.add(y.scale(s,h),y.scale(u,j)),y.scale(z,h)))
                yield seq,d,x
        for u in set(last):
            if u==seq[-1] or not dot(u,seq[-1]):
                continue
            T=list(last)
            T.remove(u)
            yield from visit(seq+(u,),T,vecs+[step(u,(a,b))])

    yield from visit((p,),list(remaining),[(h,j)])


def right(d,x,z):
    a,b=x
    c,e=z
    return dot(a,c)+d*dot(b,e)==0 and dot(a,e)+dot(b,c)==0


@lru_cache(maxsize=None)
def mate(x,p,d):
    return y.field_cross(d,rational(p),x)


old={rational(x) for x in Y}


@lru_cache(maxsize=None)
def fits(x,p):
    return x not in old and q.supports(x)=={p}


def pair(x,w):
    return tuple(sorted([x,w]))


def walk(d,x,seq):
    """Recover a set of actual pairs, stopping at the first conflict."""
    p=seq[0]
    if not fits(x,p):
        return
    v=mate(x,p,d)
    if not fits(v,p):
        return
    T=[(p,pair(x,v))]
    S=[x]
    used={x,v}
    for r in seq[1:]:
        a=mate(S[-1],r,d)
        if not fits(a,r):
            return
        b=mate(a,r,d)
        if not fits(b,r) or {a,b}&used:
            return
        used.update({a,b})
        T.append((r,pair(a,b)))
        if any(right(d,u,b) for u in S):
            return frozenset(T)
        S.append(b)


def obstruction(d,T):
    A=[x for _,ab in T for x in ab]
    if len(set(A))!=len(A):
        return False
    H={x:{b for b in A if right(d,x,b)} for x in A}
    if any(H[x]&H[z] for x in H for z in H[x]):
        return False
    return not any(all(z not in H[x] for x,z in combinations(s,2))
                   for s in product(*(a for _,a in T)))


@lru_cache(maxsize=None)
def solve(t):
    # Choose any one pole. Every retained t has eight pairs and all
    # subfamilies with fewer pairs admit a transversal.
    p=min(set(t),key=lambda p:(sum(x!=p and bool(dot(x,p)) for x in t),index[p]))
    L=list(t)
    L.remove(p)
    raw=defaultdict(set)
    n=0
    for v,d,x in paths(p,L):
        n+=1
        raw[d,x].add(v)
    both={(d,x) for d,x in raw if (d,mate(x,p,d)) in raw}
    effective={k:{w for v in raw[k] if (w:=walk(*k,v))} for k in both}
    good=set()
    merged=set()
    for (d,x),W in effective.items():
        a=mate(x,p,d)
        if x>a:
            continue
        for u,w in product(W,effective[d,a]):
            R=u|w
            if len(R)!=8 or sorted(z for z,e in R)!=sorted(t):
                continue
            merged.add((d,R))
            if obstruction(d,R):
                good.add((d,R))
    print("test",tuple(index[x] for x in t),index[p],n,len(raw),len(both),
          sum(len(w) for w in effective.values()),len(merged),len(good))
    return good


def peres():
    lines=(nxt.here.parents[1]/"experiments/local-minimality/peres33.txt").read_text().splitlines()
    assert int(lines[0])==2
    X=set()
    for row in lines[1:]:
        t=tuple(map(int,row.split()))
        X.add(y.field_norm(2,(t[::2],t[1::2])))
    assert len(X)==33
    P=tuple(p for p in Y if rational(p) in X)
    assert len(P)==9
    T=set()
    for x in X-old:
        p,=q.supports(x)
        assert p in P
        z=mate(x,p,2)
        assert z in X-old
        T.add((p,pair(x,z)))
    assert len(T)==12
    # Check invariance under signed coordinate permutations.
    for a in range(3):
        for b in range(3):
            def transform(v):
                w=list(v)
                if a==b:
                    w[a]=-w[a]
                else:
                    w[a],w[b]=w[b],w[a]
                return tuple(w)
            assert all(y.field_norm(2,(transform(u),transform(v))) in X for u,v in X)
    return P,T


def canonical(P,T):
    return min((tuple(sorted(f[x] for x in P)),tuple(sorted(f[x] for x in T)))
               for f in q.actions)


def check(bad):
    nxt.check_twelve(bad)
    # With eight poles and twelve pairs there may now be one C.
    cases=required=0
    for P in nxt.shapes(8):
        for x,U in q.C:
            if U<=set(P):
                n,residual=nxt.twelve(P,bad,x)
                cases+=1
                required+=n
                assert not residual
    print("C present",cases,required)
    hard=set()
    counts=Counter()
    for P in nxt.shapes(9):
        n,residual=nxt.twelve(P,bad)
        counts["pole sets"]+=1
        counts["after six or seven"]+=n
        counts["after quadrants"]+=len(residual)
        hard.update(canonical(P,t) for t in residual)
    print("nine poles",dict(counts),"orbits",len(hard))
    assert len(hard)==7
    poles,T=peres()
    surviving=0
    for P,r in sorted(hard):
        seats=list(q.seeds(P))
        tests={q.least(tuple(x for x in r if x not in S)) for S in seats
               if sum(x not in S for x in r)==8 and nxt.avoids(P,S,bad)}
        assert tests
        t=min(tests)
        good=solve(t)
        if not good:
            continue
        # The surviving pole multiset has this same obstruction
        # at every old selection. All twelve pairs are covered.
        surviving+=1
        assert P==poles and tuple(sorted(x for x,a in T))==r
        expected=frozenset(a for a in T if a[0] in t)
        assert good=={(2,expected)}
        used=set()
        for S in seats:
            u=frozenset(a for a in T if a[0] not in S)
            assert nxt.avoids(P,S,bad) and q.least(tuple(x for x,_ in u))==t
            assert obstruction(2,u)
            used.update(u)
        assert used==T
    assert surviving==1


if __name__=="__main__":
    check(nxt.masks(sys.argv[1]))
