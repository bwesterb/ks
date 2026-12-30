"""Rational endpoint checks and a sharpness example for 024b."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path


def excess(family,m,x):
    if family=='I':
        return x**m-(1-x)
    assert family=='II' and m>=1
    return x**(2*m-1)*(2-x)**2-(1-x)


def swap(x):
    return 4*(1-x)/(4-3*x)


def resonance():
    for family in ('I','II'):
        assert excess(family,3,Q(2,3))<0
    for family,m,l,u,i,j in [
        ('I',1,499999,500001,7,4),
        ('I',2,618033,618034,3,3),
        ('II',1,245122,245123,33,18),
        ('II',2,590675,590676,4,3),
    ]:
        a,b=Q(l,10**6),Q(u,10**6)
        assert 0<a<b<Q(2,3)
        assert excess(family,m,a)<0<excess(family,m,b)
        assert Q(2,3)<swap(b)<swap(a)<1
        for f,p in [('I',i),('II',j)]:
            assert excess(f,p,swap(b))>0
            assert excess(f,p+1,swap(a))<0
        print(family,m,'bracket',l,u,'swapped integer gaps',i,j)


def conway_kochen():
    src=Path(__file__).resolve().parents[2]/'experiments/local-minimality/ck31.txt'
    _,*lines=src.read_text().splitlines()
    V=[]
    for line in lines:
        x=list(map(int,line.split()))
        assert x[1::2]==[0,0,0]
        V.append(x[::2])
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))
    assert len(V)==31 and all(dot(v,v)>0 for v in V)
    assert all(dot(u,v)**2<dot(u,u)*dot(v,v) for u,v in combinations(V,2))
    N=[{j for j,u in enumerate(V) if dot(u,v)==0} for v in V]
    B=[{i,j,k} for i,j,k in combinations(range(len(V)),3)
       if i in N[j] and k in N[i]&N[j]]
    assert len(B)==17
    def colourable(left,blocked):
        if not left:
            return True
        b=min(left,key=lambda t:len(t-blocked))
        return any(colourable([t for t in left if p not in t],blocked|N[p])
                   for p in b-blocked)
    assert not colourable(B,set())
    counts=[sum(i in b for b in B) for i in range(len(V))]
    examples=[]
    for i,r in enumerate(counts):
        if r==3 and sum(not (b&N[i]) for b in B)==4:
            profile=sorted(sum(counts[p]>1 for p in b-{i}) for b in B if i in b)
            assert profile==[0,2,2]
            examples.append(V[i])
    assert examples==[[0,0,1]]
    print('Conway-Kochen example',examples)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    resonance()
    conway_kochen()
