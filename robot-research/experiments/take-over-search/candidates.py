import gzip,re,os
from collections import Counter,defaultdict
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'greedy.h')).read(); GU=[float(x) for x in re.search(r'GU\[512\] = \{([^}]*)\}',src)[1].split(',')]
def g6(s):
    d=[ord(c)-63 for c in s]; n=d[0]; b=[x>>i&1 for x in d[1:] for i in range(5,-1,-1)]; A=[set() for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j):
            if b[k]: A[i].add(j);A[j].add(i)
            k+=1
    return n,A
R=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../data/')
for o in (25,26,27,28):
    p=R+'order%d/candidates.g6'%o; L=(gzip.open(p+'.gz','rt') if not os.path.exists(p) else open(p)).read().split()
    N=Counter();F=defaultdict(Counter)
    for s in L:
        n,A=g6(s); T=[(a,b,c) for a in range(n) for b in A[a] if b>a for c in A[a]&A[b] if c>b]; B=[{i for i,t in enumerate(T) if v in t} for v in range(n)]
        N[len(T)]+=1
        for nm in ('plain','take'):
            S=0
            for i,t in enumerate(T):
                x=0
                for v in t: x=x*8+min(7,sum(1 for u in A[v] if u not in t and (nm=='plain' or not (B[u] and B[u]<=B[v]))))
                S+=GU[x]
            F[nm][len(T)]+=S<.9999
    print(o,'candidates by bases',dict(sorted(N.items())),'| excluded plain',{k:v for k,v in sorted(F['plain'].items()) if v},'take-over',{k:v for k,v in sorted(F['take'].items()) if v},flush=True)
