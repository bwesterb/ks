# own check of a set given by ~48 digits: right angles, margin, bases, loose bases, core, colourable?, every ray needed?
import sys,time
from decimal import Decimal as D,getcontext
from collections import Counter
getcontext().prec=60; sys.setrecursionlimit(5000)
f=sys.argv[1]; R=[tuple(map(D,l.split()[:3])) for l in open(f) if l.strip() and l[0]!='#']; n=len(R)
R=[tuple(x/(sum(y*y for y in r)).sqrt() for x in r) for r in R]; A=[0]*n; lo=[];hi=[]; same=D(1); P=0
for i in range(n):
    for j in range(i):
        z=abs(sum(a*b for a,b in zip(R[i],R[j]))); same=min(same,1-z)
        if z<D('1e-25'): A[i]|=1<<j; A[j]|=1<<i; lo.append(z); P+=1
        else: hi.append(z)
T=[(i,j,k) for i in range(n) for j in range(i) if A[i]>>j&1 for k in range(j) if A[i]>>k&1 and A[j]>>k&1]; t=Counter(v for q in T for v in q); loose=[q for q in T if all(t[v]==1 for v in q)]
print(f,n,'rays',P,'pairs',len(T),'bases, at most',max(t.values()),'on a ray, rays in no base',n-len(t),'|',len(loose),'loose, core',n-3*len(loose),'| largest zero %.0e, least other %.0e, least distance %.0e'%(max(lo),min(hi),same),flush=True)
BM=[(sum(1<<v for v in q),q) for q in T]
def col(B,t0,L):
    def go(one,zero,B):
        if time.time()-t0>L: raise TimeoutError
        while True:
            C=[];best=9;b=0
            for m in B:
                if m&one: continue
                fr=m&~zero; c=fr.bit_count()
                if c==0: return False
                C.append(m)
                if c<best: best=c;b=fr
            B=C
            if not B: return True
            if best>1: break
            v=b.bit_length()-1; one|=b; zero|=A[v]
            if one&zero: return False
        o=[v for v in range(n) if b>>v&1]; o.sort(key=lambda v:-(A[v]&~zero).bit_count())
        for v in o:
            if go(one|1<<v,zero|A[v],B): return True
            zero|=1<<v
        return False
    return go(0,0,B)
t0=time.time()
try:
    print('  colourable:',col([m for m,q in BM],t0,50),'%.1f s'%(time.time()-t0),flush=True); need=0
    for v in range(n): need+=col([m for m,q in BM if v not in q],time.time(),20)
    print('  rays needed',need,'of',n)
except TimeoutError: print('  time limit')
