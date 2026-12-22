# combo.py d : all disconnected wild 4-sets (from components of size 1,2,3 of ck) that can be completed with <=d rays of D1
import sys,itertools,collections
from base import *
def rd(f,k):
    x=[int(t) for l in open(f) for t in l.split()][::2];V=[tuple(x[i:i+3]) for i in range(0,len(x),3)]
    return [tuple(V[i:i+k]) for i in range(0,len(V),k)]
R=[v[0] for v in rd('ck31.body',1)];nc=len(R);S=set(R);U=R[:]
for a,b in itertools.combinations(R,2):
    x=norm(cross(a,b))
    if x not in S:S.add(x);U.append(x)
G=[]
for p in itertools.permutations(range(3)):
    for e in itertools.product([1,-1],repeat=2):
        f=lambda v,p=p,e=e:norm((v[p[0]],e[0]*v[p[1]],e[1]*v[p[2]]))
        if all(f(v) in set(R) for v in R): G.append(f)
d=int(sys.argv[1]);memo={}
def nb(v):
    if v not in memo: memo[v]=[i for i,u in enumerate(U) if dot(u,v)==0]
    return memo[v]
adj=lambda i,j:dot(U[i],U[j])==0
def opts(c,d):
    k=len(c);N=[nb(v) for v in c];I=[[j for j in range(k) if j!=i and dot(c[i],c[j])==0] for i in range(k)]
    D=sorted({u for n in N for u in n if u>=nc});res=[]
    def ok(T):
        T=set(T)
        for i in range(k):
            m=[u for u in N[i] if u<nc or u in T]
            if len(m)+len(I[i])<3: return False
            if not (any(q in I[p] for p in I[i] for q in I[i]) or any(u in N[j] for j in I[i] for u in m) or any(adj(a,b) for a,b in itertools.combinations(m,2))): return False
        return True
    for r in range(d+1):
        for T in itertools.combinations(D,r):
            if not any(o<=set(T) for o in res) and ok(T): res.append(frozenset(T))
    return res
L={}
for k in (1,2,3):
    full=set(tuple(sorted(f(v) for v in c)) for c in rd(f'ew/ck.c{k}',k) for f in G)
    L[k]=[(c,o) for c in full for o in [opts(c,d)] if o]
    print(k,len(full),"usable",len(L[k]),flush=True)
def join(A,B):
    out={}
    for c,o in A:
        for c2,o2 in B:
            if any(v in c for v in c2): continue
            q={a|b for a in o for b in o2 if len(a|b)<=d}
            if q and all(dot(a,b) for a in c for b in c2): out[tuple(sorted(c+c2))]=list(q)
    return list(out.items())
P=join(L[1],L[1]);print("11:",len(P),flush=True)
tot=set()
for nm,X in (("1111",join(P,L[1]) if P else []),("211",join(L[2],P)),("22",join(L[2],L[2])),("31",join(L[3],L[1]))):
    if nm=="1111": X=join(X,L[1])
    print(nm,len(X),flush=True);tot|={c for c,o in X}
C=set(min(tuple(sorted(f(v) for v in c)) for f in G) for c in tot);print("total",len(tot),"classes",len(C))
open(f'ew/ck.dis4.d{d}','w').write("".join(" ".join(f"{t} 0" for v in c for t in v)+"\n" for c in sorted(C)))
