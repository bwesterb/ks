import os; ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../')
# degree-3 rays: do they form a forest apart from the bases?  extra pairs >= (4n-7T+1)/3 ; low <= extra + T - 1
import sys,gzip
from itertools import combinations
def dec(s):
    n=ord(s[0])-63; b=[(ord(c)-63)>>i&1 for c in s[1:] for i in range(5,-1,-1)]; A=[set() for _ in range(n)]
    for (i,j),x in zip(((i,j) for j in range(n) for i in range(j)),b):
        if x: A[i].add(j); A[j].add(i)
    return A
def test(s):
    A=dec(s); n=len(A); T=[t for t in combinations(range(n),3) if t[1] in A[t[0]] and t[2] in A[t[0]]&A[t[1]]]; bp={p for t in T for p in combinations(t,2)}
    E=[(i,j) for i in range(n) for j in A[i] if i<j and (i,j) not in bp]; L={v for v in range(n) if len(A[v])==3}
    # incidence forest: nodes = low rays + bases with >=1 low ray ; edges = membership ; plus outside pairs
    p={}; f=lambda x:x if p.setdefault(x,x)==x else f(p[x]); cyc=False
    for k,t in enumerate(T):
        for v in t:
            if v in L:
                a,b=f(v),f(('b',k)); cyc|=a==b; p[a]=b
    for a,b in E:
        if a in L and b in L: x,y=f(a),f(b); cyc|=x==y; p[x]=y
    cover=all(any(v in t for t in T) for v in range(n)); mind=min(map(len,A))
    return cyc,cover and mind>=3,3*len(E)>=4*n-7*len(T)+1,len(L)<=len(E)+len(T)-1,len(L),len(E)
for nm,it in (('order 27',open(ROOT+'data/order27/candidates.g6')),('order 28',(l for k,l in enumerate(gzip.open(ROOT+'data/order28/candidates.g6.gz','rt')) if k%60==0)),('eleven-29',open(ROOT+'experiments/rigidity/eleven-29.g6'))):
    R=[test(l.split()[0]) for l in it]; ok=[r for r in R if r[1]]
    print(nm,len(R),'degree>=3 and covered',len(ok),'| cycles',sum(r[0] for r in ok),'| pair bound broken',sum(not r[2] for r in ok),'| low bound broken',sum(not r[3] for r in ok),'| mean low %.1f'%(sum(r[4] for r in R)/len(R)),'| extra pairs',min(r[5] for r in R),max(r[5] for r in R),flush=True)
