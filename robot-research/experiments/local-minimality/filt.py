# filt.py base.json-less: filter components: keep those for which some <=d rays of D1 give every wild ray degree>=3 and a triangle
import sys,itertools,collections
from base import *
R=[tuple(map(int,l.split()[::2])) for l in open('ck31.txt') if len(l.split())==6]
nc=len(R);S=set(R);U=R[:]
for a,b in itertools.combinations(R,2):
    x=norm(cross(a,b))
    if x not in S:S.add(x);U.append(x)
f,k,out=sys.argv[1],int(sys.argv[2]),sys.argv[3]
memo={}
def nb(v):
    if v not in memo: memo[v]=[i for i,u in enumerate(U) if dot(u,v)==0]
    return memo[v]
Ls=[tuple(map(int,l.split()[::2])) for l in open(f)]
import re
cs=[]
tok=[list(map(int,l.split())) for l in open(f)]
flat=[x for t in tok for x in t][::2]
V=[tuple(flat[i:i+3]) for i in range(0,len(flat),3)]
cs=[V[i:i+k] for i in range(0,len(V),k)]
adj=lambda i,j:dot(U[i],U[j])==0
best=[]
for c in cs:
    N=[nb(v) for v in c];I=[[j for j in range(k) if j!=i and dot(c[i],c[j])==0] for i in range(k)]
    D=sorted({u for n in N for u in n if u>=nc})
    def ok(T):
        T=set(T)
        for i in range(k):
            m=[u for u in N[i] if u<nc or u in T]
            if len(m)+len(I[i])<3: return False
            if not (any(q in I[p] for p in I[i] for q in I[i]) or any(u in N[j] for j in I[i] for u in m) or any(adj(a,b) for a,b in itertools.combinations(m,2))): return False
        return True
    r=99
    for d in range(0,7):
        if any(ok(T) for T in itertools.combinations(D,d)): r=d;break
    best.append(r)
print(f,len(cs),"min D1 needed:",sorted(collections.Counter(best).items()),flush=True)
for d in range(1,7):
    open(f'{out}.d{d}','w').write("".join(" ".join(f"{t} 0" for v in c for t in v)+"\n" for c,r in zip(cs,best) if r<=d))
