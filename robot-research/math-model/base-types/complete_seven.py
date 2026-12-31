"""056bp23. Seven disjoint real bases with all 21 contacts."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'frame-cliques'))
from eight_exact import K,a
from nine_fields import Poly
from orders import constraints,propagate

CODE='-0001120-0111200-1122012-2100122-0101010-2011202-'
BASES=[tuple(range(3*i,3*i+3)) for i in range(7)]
V=range(21)


def logarithms(source):
    patterns,signs,kept=0,0,[]
    for line in source:
        if line.startswith('#'):
            s=line.split()[1]
            assert len(s)==49
            patterns+=1
            continue
        signs+=1
        M=tuple(map(int,line.split()))
        d,E,L=constraints(s,M)
        assert d==84
        if propagate(d,E,L,True) is None:
            continue
        if propagate(d,E,L,False) is None:
            continue
        kept.append(s)
    print('patterns, assignments, survivors',patterns,signs,len(kept))
    assert (patterns,signs,kept)==(363,387,[CODE])


def edges():
    E={q for f in BASES for q in combinations(f,2)}
    for i,j in combinations(range(7),2):
        E.add((3*i+int(CODE[7*i+j]),3*j+int(CODE[7*j+i])))
    return E


def vectors(x,y,formal=False):
    G=x*y*(x+1),x,1
    E=edges()
    def zero(v):
        return not any(Poly(v).values()) if formal else not v

    r=[None]*21
    r[12:18]=[(1,0,0),(0,1,0),(0,0,1),(0,1,1),(1,1,-x),(-1,y,-x*y)]
    def dot(i,j):
        return sum(t*a*b for t,a,b in zip(G,r[i],r[j]))

    def put(k,i,j,p):
        assert r[k] is None
        r[k]=p
        assert tuple(sorted((i,k))) in E and tuple(sorted((j,k))) in E
        assert zero(dot(i,k)) and zero(dot(j,k))
        if formal:
            # At least one coordinate of strict sign at any positive x,y.
            assert any(q and (min(q)>0 or max(q)<0) for z in p
                       for q in [list(Poly(z).values())])

    h=x+1
    b=y+1
    t=y*h
    w=x*y+x+y
    put(1,12,15,(0,-1,x))
    put(4,13,16,(-1,0,-t))
    put(10,16,4,(-1,w,x))
    put(11,14,10,(-w,-t,0))
    put(7,14,11,(1,-w,0))
    put(9,10,11,(1,-w,w*w+t))
    put(0,1,9,(-h*b,x,x))
    put(8,15,7,(w,t,-x*t))
    put(20,17,9,(t,x*x+t*h,x*x))
    put(2,1,0,(-1,-t*b,-t*b))
    put(3,4,0,(x,w*(t+1),-x*x))
    put(6,7,3,(x*w,x*t,t*h*b*w))
    put(18,13,2,(-b,0,x))
    put(19,8,18,(1,h*y*y-x,t*b))
    put(5,4,3,(t+1,-x,-x*(t+1)))
    P=t*t*b-x*x
    assert (18,20) in E and (6,8) in E
    assert zero(dot(18,20)+x*P)
    assert zero(dot(6,8)+x*t*(h*P+x*x*(1-t)))
    return r


# Realisation at x=a, y=a^2-1. Thus y(x+1)=1 and G=(a,a,1).
G=(a,a,K(1))


def dot(p,q):
    return sum(u*v*w for u,v,w in zip(p,q,G))


def normal(p,q):
    return tuple((p[i-2]*q[i-1]-p[i-1]*q[i-2])*G[i-2]*G[i-1] for i in range(3))


def geometry():
    assert not (a*a*a+a*a-a-2)
    assert not ((a*a-1)*(a+1)-1)
    old=vectors(a,a*a-1)
    E=edges()
    for i,j in combinations(V,2):
        assert any(normal(old[i],old[j]))
        assert (not dot(old[i],old[j]))==((i,j) in E)
    triples=[t for t in combinations(V,3) if t not in BASES and
             all(q in E for q in combinations(t,2))]
    assert triples==[(0,3,6),(1,12,15),(4,10,16),(7,11,14)]
    return old,triples


def support(old,p):
    return tuple(i for i,t in enumerate(old) if not dot(p,t))


def poles(old):
    return {support(old,p):p for i,j in combinations(V,2) for p in [normal(old[i],old[j])]}


def bases_with_two_marks(old,P):
    for s,p in P.items():
        for u in old:
            q=normal(p,u)
            if any(q):
                yield tuple(sorted((s,support(old,q),support(old,normal(p,q)))))


def extensions(old):
    P=poles(old)
    own={support(old,t):i for i,t in enumerate(old)}
    assert len(own)==21 and own.keys()<=P.keys()
    freq=Counter(len(s)-(2 if s in own else 0) for s in P)
    print('poles',len(P),sorted(freq.items()))
    assert freq==Counter({1:3,2:87,3:6})
    initial={tuple(sorted(support(old,old[i]) for i in f)) for f in BASES}
    count=0
    for z in set(bases_with_two_marks(old,P))-initial:
        shared={own[t]//3 for t in z if t in own}
        contacts=[i//3 for t in z for i in t if i//3 not in shared]
        assert len(set(contacts))==len(contacts)<=4
        if len(contacts)==4:
            count+=1
    print('four contacts',count)
    assert count==66


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    logarithms(sys.stdin)
    vectors(Poly({(1,0):1}),Poly({(0,1):1}),True)
    old,extra=geometry()
    extensions(old)
