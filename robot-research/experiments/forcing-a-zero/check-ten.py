"""Ten bases on 25 rays that force ray 0 to be 0: exact check of ten-on-25.txt (plain python)."""
from fractions import Fraction as F
from itertools import combinations
import os
for fn in ('ten-on-25.txt',):
    M=None;V=[];T=[]
    for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),fn)):
        if l[0]=='M': M=[F(x) for x in l.split()[1:]]
        elif l.startswith('ray'): V.append([[F(x) for x in p.split()] for p in l.split('|')[1:]])
        elif l.startswith('base'): T.append(tuple(map(int,l.split()[1:])))
        elif l.startswith('# field'): t=float(l.split('t =')[1].split(',')[0])
    d=len(M)-1
    def mul(a,b):
        r=[F(0)]*(2*d-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b): r[i+j]+=x*y
        for k in range(2*d-2,d-1,-1):
            c=r[k]/M[d]
            for i in range(d+1): r[k-d+i]-=c*M[i]
        return r[:d]
    def dot(a,b): s=[F(0)]*d; [s.__setitem__(i,s[i]+z) for x,y in zip(a,b) for i,z in enumerate(mul(x,y))]; return s
    n=len(V); O=[set() for _ in V]
    for i,j in combinations(range(n),2):
        if not any(dot(V[i],V[j])): O[i].add(j);O[j].add(i)
    ev=lambda p:sum(float(c)*t**i for i,c in enumerate(p)); N=[[ev(p) for p in v] for v in V]
    N=[[x/sum(y*y for y in v)**.5 for x in v] for v in N]; near=max(abs(sum(a*b for a,b in zip(N[i],N[j]))) for i,j in combinations(range(n),2))
    def col(TT,D):
        for i,b in enumerate(TT):
            if not D&set(b): return any(not O[r]&D and col(TT,D|{r}) for r in b)
        return True
    print(fn,'t is a root: %.1e'%abs(sum(float(c)*t**i for i,c in enumerate(M))),'rays',n,'edges',sum(map(len,O))//2,'bases ok',all(b in O[a] for q in T for a,b in combinations(q,2)),len(T),'v in a base',any(0 in q for q in T),'largest |cos| %.4f'%near,'v=1 possible',col(T,{0}),'all needed',all(col(T[:i]+T[i+1:],{0}) for i in range(len(T))),'touched',sum(any(r in O[0] for r in q) for q in T))
