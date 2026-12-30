#!/usr/bin/env python3
"""interval.py FILE.g6 .. : tests for "this graph has no position in space" (round 38).  Needs numpy.
c(v,w) = squared cosine of the angle of two rays.  Printed per file: number of graphs, and how many each test excludes:
  angle     some ray and base with sum of the bounds below 1
  halves    three halves: some ray within 45 degrees of a whole base, or a forced right angle closes a ring of four; whole numbers only
  interval  every c gets an interval, shrunk by: base sums to 1, orthogonal pairs at most 1, a row of four p-a-b-q gives
            c(p,q) = (1-c(p,b))(1-c(a,q)), and the bounds for pairs refuted by at most 2, 3, 5 forced moves
Floating point.  The bounds for 2 and 3 moves are proved by hand (round 27), for 4 and 5 by interval arithmetic (../angle-rule/bb.cpp)."""
import sys, math
from itertools import combinations
from collections import defaultdict
import numpy as np
E = 1e-9
def g6(s):
    d=[ord(c)-63 for c in s]; n=d[0]; b=[x>>i&1 for x in d[1:] for i in range(5,-1,-1)]; A=[set() for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j):
            if b[k]: A[i].add(j);A[j].add(i)
            k+=1
    return A
def tri(A): n=len(A); return [(a,b,c) for a in range(n) for b in A[a] if b>a for c in A[a]&A[b] if c>b]
def bad(A):
    n=len(A); return any(len(A[a]&A[b])>1 for a,b in combinations(range(n),2))
def col(A,T,D=frozenset()):
    for t in T:
        if not D&set(t): return any(not A[r]&D and col(A,T,D|{r}) for r in t)
    return True
K=lambda a,b:(min(a,b),max(a,b))
def step(A):                        # literals c and 1-c of every pair, arcs u <= w, closure by bit sets
    n=len(A); T=tri(A); id={}; 
    for a,b in combinations(range(n),2):
        if b not in A[a]: id[a,b]=2*len(id)
    N=2*len(id); R=[1<<i for i in range(N)]; G=[0]*N
    def le(i,j): G[i]|=1<<j; G[j^1]|=1<<(i^1)
    U=[]
    for v in range(n):
        for a in range(n):
            if a!=v and a not in A[v]:
                for b in A[a]:
                    if b!=v and b not in A[v]: le(id[K(v,a)],id[K(v,b)]^1)              # c(v,a) <= 1-c(v,b)
        for t in T:
            if v in t: continue
            o=[x for x in t if x not in A[v]]
            if len(o)==2: le(id[K(v,o[0])]^1,id[K(v,o[1])])                           # 1-c(v,a) <= c(v,b)
            else: U.append((v,t))
    for i in range(N):
        S=1<<i; st=[i]
        while st:
            u=st.pop(); w=G[u]&~S; S|=w
            while w: b=w&-w; st.append(b.bit_length()-1); w^=b
        R[i]=S
    ge=lambda i,j: R[i^1]>>j&1 or (h(i) and h(j)); h=lambda i:R[i^1]>>i&1
    F0=set()
    for v,t in U:
        j=[id[K(v,x)] for x in t]; g=[ge(j[1],j[2]),ge(j[0],j[2]),ge(j[0],j[1])]
        if all(g) or any(g[k] and h(j[k]) for k in range(3)): return 'halves',None
        F0|={K(v,t[k]) for k in range(3) if g[k]}
    return 'go',F0
def halves(A):
    A=[set(a) for a in A]
    while True:
        r,f=step(A)
        if r=='halves': return r
        if not f: return 'passes'
        for a,b in f: A[a].add(b);A[b].add(a)
        if bad(A): return 'ring of four'
PH={1:90,2:70.52877,3:63.43494,4:56.0,5:49.4,6:40.98,7:34.85,8:28.85,9:22.94,10:17.09,11:11.29}
def cells(A):
    n=len(A); T=[(a,b,c) for a in range(n) for b in A[a] if b>a for c in A[a]&A[b] if c>b]; S={}
    for u in range(n):
        for w in range(u+1,n):
            if w in A[u]: continue
            one={u:frozenset(),w:frozenset()}; best=99      # ray -> set of forced rays needed (itself included)
            for _ in range(12):
                ch=False
                def kill(r):                                  # cheapest reason for r = 0
                    return min((one[x] for x in A[r] if x in one),key=len,default=None)
                for t in T:
                    K=[kill(r) for r in t]
                    if None not in K: best=min(best,len(K[0]|K[1]|K[2])+1)
                    for i in range(3):
                        a,b=K[i-1],K[i-2]; r=t[i]
                        if a is None or b is None: continue
                        s=a|b|{r}
                        if r not in one or len(s)<len(one[r]): one[r]=s; ch=True
                for r in list(one):                           # two orthogonal ones
                    for x in A[r]:
                        if x in one: best=min(best,len(one[r]|one[x])+0)
                if not ch: break
            S[u,w]=max(best,1)
    return n,T,S
def angle(A):
    n,T,S=cells(A); m=9
    for u in range(n):
        for t in T:
            if u in t: continue
            m=min(m,sum(0 if r in A[u] else math.cos(math.radians(PH.get(S[min(u,r),max(u,r)],0)))**2 for r in t))
    return m
def interval(A,smax,rounds=60):
    n,T,S=cells(A); lo=np.zeros((n,n)); hi=np.ones((n,n))
    for u in range(n):
        for w in A[u]: hi[u,w]=0
    B={2:1/9,3:.2,4:.3128,5:.4236}                       # upper bounds of cos^2 (56.0 -> .3127, 49.4 -> .4235, rounded up)
    for (u,w),s in S.items():
        if s<=smax:
            b=0 if s<2 else B[s]; hi[u,w]=hi[w,u]=min(hi[u,w],b)
    np.fill_diagonal(lo,1); np.fill_diagonal(hi,1)
    P=[(p,a,b,q) for a in range(n) for b in A[a] for p in A[a] for q in A[b] if p!=b and q!=a and p!=q and p not in A[b] and q not in A[a]]
    P=np.array([x for x in P if x[0]<x[3]]); ED=np.array([(a,b) for a in range(n) for b in A[a]]); TT=np.array(T)
    def up(M,i,j,v,f): f.at(M,(i,j),v); f.at(M,(j,i),v)
    for r in range(rounds):
        s0=(hi-lo).sum()
        for k in range(3):                               # rows: base sums to 1 for every v (also v in the base: 1+0+0)
            x,y,z=TT[:,k],TT[:,k-1],TT[:,k-2]
            for v in range(n): up(hi,np.full(len(x),v),x,1-lo[v,y]-lo[v,z]+E,np.minimum); up(lo,np.full(len(x),v),x,1-hi[v,y]-hi[v,z]-E,np.maximum)
        for v in range(n): up(hi,np.full(len(ED),v),ED[:,0],1-lo[v,ED[:,1]]+E,np.minimum)
        p,a,b,q=P.T                                      # c(p,q) = (1-c(p,b))(1-c(a,q))
        up(hi,p,q,(1-lo[p,b])*(1-lo[a,q])+E,np.minimum); up(lo,p,q,(1-hi[p,b])*(1-hi[a,q])-E,np.maximum)
        for (i,j),(k,l) in (((p,b),(a,q)),((a,q),(p,b))):
            m=1-lo[k,l]; g=m>1e-6; up(hi,i[g],j[g],1-lo[p,q][g]/m[g]+E,np.minimum)
            m=1-hi[k,l]; g=m>1e-6; up(lo,i[g],j[g],np.maximum(0,1-hi[p,q][g]/m[g])-E,np.maximum)
        if (lo>hi+1e-6).any(): return 'excluded'
        if s0-(hi-lo).sum()<1e-4: break
    return 'passes'

def one(s):
    A = g6(s); T = tri(A)
    return angle(A) < 1 - 1e-9, halves(A) != 'passes', *(interval(A, k) != 'passes' for k in (2, 3, 5)), not bad(A), len(A) > 60 or not col(A, T)
if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    for f in sys.argv[1:]:
        L = [l.split()[0] for l in open(f) if l.strip()]
        with ProcessPoolExecutor(8) as ex: R = list(ex.map(one, L))
        k = [sum(r[i] for r in R) for i in range(7)]
        print('%-22s graphs %3d | excluded by angle %3d, halves %3d, interval with 2, 3, 5 moves %3d %3d %3d | no ring of four %d, no colouring %d' % (f, len(L), *k))
