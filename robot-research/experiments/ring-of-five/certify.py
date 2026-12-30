#!/usr/bin/env python3
"""certify.py FILE.g6[.gz] .. [-o OUT.jsonl.gz] : the ring-of-five test for every graph (needs numpy and scipy).
Prints how many graphs are excluded with a certificate in whole numbers, and how many satisfy all rules (floating point)."""
import sys,json,gzip
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import numpy as np, time
from fractions import Fraction as Q
from math import lcm, gcd
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, csr_matrix
def g6(s):
    b=[ord(c)-63 for c in s]; n=b[0]; A=[set() for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j):
            if b[1+k//6]>>(5-k%6)&1: A[i].add(j); A[j].add(i)
            k+=1
    return A
def bases(A): return [(a,b,c) for a in range(len(A)) for b in sorted(A[a]) if b>a for c in sorted(A[a]&A[b]) if c>b]
def rings(A):                       # 5-cycles without a chord, each once: smallest first, second < last
    R=[]
    for a in range(len(A)):
        for b in A[a]:
            if b<a: continue
            for e in A[a]:
                if e<=b or e in A[b]: continue
                for c in A[b]:
                    if c<=a or c in A[a] or c in A[e]: continue
                    for d in A[c]&A[e]:
                        if d>a and d not in A[a] and d not in A[b]: R.append((a,b,c,d,e))
    return R
def constraints(A,ring=True):       # list of (kind, rays, pairs, rhs)
    n=len(A); T=bases(A); L=[]; E=[(a,b) for a in range(n) for b in sorted(A[a]) if b>a]
    P=lambda v,w:(min(v,w),max(v,w))
    for v in range(n):
        for t in T:
            if v not in t: L.append(('R',(v,)+t,[P(v,x) for x in t if x not in A[v]],1))
        for a,b in E:
            if v!=a and v!=b:
                q=[P(v,x) for x in (a,b) if x not in A[v]]
                if q: L.append(('E',(v,a,b),q,1))
    if ring:
        for r in rings(A): L.append(('P',r,[P(r[i],r[(i+2)%5]) for i in range(5)],2))
    return L
def matrix(A,L):
    n=len(A); id={}
    for i in range(n):
        for j in range(i+1,n):
            if j not in A[i]: id[i,j]=len(id)
    I=[];J=[]
    for k,(_,_,q,_) in enumerate(L):
        for p in q: I.append(id[p]); J.append(k)
    return id,csr_matrix((np.ones(len(I)),(I,J)),shape=(len(id),len(L)))
def farkas(L,M,w=None):                    # least sum of |multipliers|, contradiction normed to -1
    m=len(L); R=[k for k in range(m) if L[k][0]=='R']; b=np.array([x[3] for x in L],float)
    G=csc_matrix(M)
    from scipy.sparse import hstack
    B=hstack([G,-G[:,R]],format='csr'); bb=np.concatenate([b,-b[R]])
    w=np.ones(m) if w is None else w
    s=linprog(np.r_[w,w[R]],A_ub=-B,b_ub=np.zeros(B.shape[0]),A_eq=csr_matrix(bb),b_eq=[-1],bounds=(0,None),method='highs-ds')
    if s.status==2: return None
    if s.status!=0: return 'status%d'%s.status
    y=s.x[:m].copy(); y[R]-=s.x[m:]; return y
def good(L,y):                      # exact check here too; the separate program is check.py
    S={}; c=0
    for k,v in y.items():
        if L[k][0]!='R' and v<0: return False
        c+=v*L[k][3]
        for p in L[k][2]: S[p]=S.get(p,0)+v
    return c<0 and all(v>=0 for v in S.values())
def rational(L,y):
    nz={k:v for k,v in enumerate(y) if abs(v)>1e-9}
    for lim in (12,100,1000,10**4,10**5):
        z={k:Q(v).limit_denominator(lim) for k,v in nz.items()}
        if good(L,z): return z
    return exact(L,nz)
def exact(L,nz):                    # the vertex solved exactly: pairs whose sum is 0 (floating), contradiction = -1
    S={}
    for k in nz:
        for p in L[k][2]: S.setdefault(p,{})[k]=Q(1)
    rows=[(r,Q(0)) for p,r in S.items() if abs(sum(nz[k] for k in r))<1e-8]+[({k:Q(L[k][3]) for k in nz},Q(-1))]; piv={}
    for r,b in rows:
        r=dict(r)
        while True:
            h=[k for k in r if k in piv]
            if not h: break
            for k in h:
                f=r.pop(k,None)
                if not f: continue
                for j,v in piv[k][0].items():
                    u=r.get(j,0)-f*v
                    if u: r[j]=u
                    else: r.pop(j,None)
                b-=f*piv[k][1]
        if not r: 
            if b: return None
            continue
        k=min(r); f=r.pop(k); piv[k]=({j:v/f for j,v in r.items()},b/f)
    z={}
    free=[k for k in nz if k not in piv]
    for k in free: z[k]=Q(nz[k]).limit_denominator(1000)
    def val(k):
        if k not in z: z[k]=piv[k][1]-sum(v*val(j) for j,v in piv[k][0].items())
        return z[k]
    for k in nz: val(k)
    z={k:v for k,v in z.items() if v}
    return z if good(L,z) else None
def solution(L,M):                  # a point: least violation of the rings
    from scipy.sparse import hstack
    R=[k for k in range(len(L)) if L[k][0]=='R']; U=[k for k in range(len(L)) if L[k][0]!='R']; N=M.shape[0]
    G=csr_matrix(M.T); b=np.array([x[3] for x in L],float); t=csc_matrix(np.array([[-1.0 if L[k][0]=='P' else 0.] for k in U]))
    s=linprog(np.r_[np.zeros(N),1],A_ub=hstack([G[U],t],format='csr'),b_ub=b[U],A_eq=hstack([G[R],csc_matrix((len(R),1))],format='csr'),b_eq=b[R],bounds=(0,None),method='highs')
    return s
def whole(z):
    D=1; g=0
    for v in z.values(): D=lcm(D,v.denominator)
    w={k:int(v*D) for k,v in z.items() if v}
    for v in w.values(): g=gcd(g,v)
    return D,{k:v//g for k,v in w.items()}
def find(A,tries=0):
    L=constraints(A); id,M=matrix(A,L); y=farkas(L,M)
    if y is None:
        s=solution(L,M)
        return ('sol',s.fun,{p:s.x[i] for p,i in id.items()}) if s.status==0 else ('?','no certificate, no solution: %d'%s.status)
    if isinstance(y,str): return ('?',y)
    z=rational(L,y); g=np.random.default_rng(1)
    size=lambda z:max(map(abs,whole(z)[1].values())) if z else 1e99
    for _ in range(tries):          # other weights: smaller multipliers
        if size(z)<=2: break
        y=farkas(L,M,g.uniform(.3,1.7,len(L))*np.array([1 if x[0]!='P' else g.choice([.3,1,2]) for x in L]))
        z=min(z,rational(L,y),key=size) if y is not None and not isinstance(y,str) else z
    if z is None: return ('?','not rational')
    D,w=whole(z); return ('cert',D,[(L[k][0],L[k][1],v) for k,v in w.items()])
def job(s): r=find(g6(s)); return s,r[0],r[2] if r[0]=='cert' else r[1]
if __name__=='__main__':
    a=sys.argv[1:]; o=gzip.open(a[a.index('-o')+1],'wt') if '-o' in a else None; a=a[:a.index('-o')] if o else a
    with ProcessPoolExecutor(4) as ex:
        for f in a:
            J=[l.split()[0] for l in (gzip.open(f,'rt') if f.endswith('gz') else open(f)) if l.strip()]; c=Counter()
            for s,k,x in ex.map(job,J,chunksize=5):
                c['excluded' if k=='cert' else 'satisfies the rules' if k=='sol' and x<1e-7 else 'unclear']+=1
                if o and k=='cert': o.write(json.dumps([s,x])+'\n')
            print(f,dict(c),flush=True)
