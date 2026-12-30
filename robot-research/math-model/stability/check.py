"""Directed bounds and incidence counts. Run with assertions enabled."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'twelve-bases'))
from check import G,S

U=10**7
A=155524
B=26240

@lru_cache(None)
def shared(k,m):
    r=2*k
    if not m:return 0
    q=((r+m)*G(Q(r,r+m))-r*G(1))/2
    if k==2 and m==1:
        q=(3*G(Q(2,3))-2*G(1))/2
    return (U*q.hi+S-1)//S

def J(d):
    return A*min(2,d)+B*max(0,d-2)

def score(k,z,m):
    D=[m+sum(z)-j for j in z]
    p=min(shared(k,m+sum(z)),sum(map(J,D)))
    if k==2:
        p=min(p,shared(k,m)+A*sum(z))
    return sum(max(0,d-2) for d in D),p

def structures(w):
    for s in range(1,w+1):
        for ks in combinations_with_replacement(range(2,w+2),s):
            if sum(ks)!=w+s:continue
            groups=list(combinations(range(s),2))+list(combinations(range(s),3))
            for h in range(s):
                for H in combinations(groups,h):
                    # Ignore hypergraphs that would have a cycle of length 3 or 4.
                    eq=list(range(s))
                    for F in H:
                        vals={eq[j] for j in F}
                        if len(vals)!=len(F):break
                        eq=[min(vals) if t in vals else t for t in eq]
                    else:
                        Z=[tuple(sorted([len(F)-1 for F in H if i in F])) for i in range(s)]
                        if any(len(z)>k for z,k in zip(Z,ks)):continue
                        if sum(ks)-sum(len(F)-1 for F in H)>11:continue
                        yield tuple((k,(0,)*(k-len(z))+z) for k,z in zip(ks,Z))

def uncovered(Y):
    n=33-sum(k for k,z in Y)
    v=2*n*A
    for k,z in Y:
        allowed=[p for m in range(12-k) for c,p in [score(k,z,m)] if c==0]
        if not allowed: return U
        v+=max(allowed)
    return U-v

def need(Y):
    n=33-sum(k for k,z in Y)
    dp={0:2*n*A}
    for k,z in Y:
        new={}
        for m in range(12-k):
            cost,p=score(k,z,m)
            for x,v in dp.items():
                new[x+cost]=max(new.get(x+cost,0),v+p)
        dp=new
    return min(x+max(0,(U-v+B-1)//B) for x,v in dp.items())

if __name__=='__main__':
    assert (G(Q(1,2))-G(1)/2).hi*U<S*A
    assert ((3*G(Q(1,3))-2*G(Q(1,2)))/2).hi*U<S*B
    if not __debug__: raise SystemExit("Run with assertions enabled")
    for z,bound in zip(combinations_with_replacement(range(3),2),[152221,231000,311048,76000,155524,0]):
        assert 4*A-score(2,z,2-max(z))[1]>=bound
    assert 6*A-shared(3,3)>=228332
    assert all(2*k*A-shared(k,2)>264584 for k in range(3,12))
    for k in range(2,12):
        print('k',k,'m=2,3',shared(k,2),shared(k,3))
    for w in range(2,5):
        cases=sorted(set((need(Y),tuple(sorted(Y))) for Y in structures(w)))
        print("minimum uncovered",min(uncovered(Y) for Y in structures(w)))
        print(33-w,'rays',len(cases),'profiles')
        for pair in cases: print(*pair)
