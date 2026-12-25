# properties of candidates: vertex-critical?, edge-critical?, separators, cross weights
from common import *
from itertools import combinations
import ctypes
L=ctypes.CDLL('./libk.so')
def arr(E): return (ctypes.c_int*(2*len(E)))(*[x for e in E for x in e])
def col(n,E,al=None): return bool(L.colourable(n,len(E),arr(E),bytes(al) if al else None))
def tris(n,E):
    S=set(E);N=[set() for _ in range(n)]
    for a,b in E: N[a].add(b);N[b].add(a)
    return N,[(a,b,c) for a,b in E for c in N[a]&N[b] if c>b]
def comps(n,N,rem):
    seen=set(rem);r=[]
    for i in range(n):
        if i in seen: continue
        st=[i];seen.add(i);k=0
        while st:
            x=st.pop();k+=1
            for y in N[x]:
                if y not in seen: seen.add(y);st.append(y)
        r.append(k)
    return sorted(r)
def props(n,E,seps=True):
    N,T=tris(n,E);P={}
    P['vcrit']=all(col(n,E,[0 if j==i else 1 for j in range(n)]) for i in range(n))
    P['ecrit']=all(col(n,E[:i]+E[i+1:]) for i in range(len(E)))
    if seps:
        s2=s3=None
        P['cut2']=any(len(comps(n,N,s))>1 for s in combinations(range(n),2))
        m3=0
        for s in combinations(range(n),3):
            c=comps(n,N,s)
            if len(c)>1: m3=max(m3,sum(c)-max(c))
        P['cut3side']=m3
    k=[sum(v in t for t in T) for v in range(n)]
    P['flat']=max(k)<=2
    P['bases']=len(T);P['m']=len(E)
    return P
if __name__=='__main__':
    from collections import Counter
    D='/home/claude/scm/ks/robot-research/data/'
    for f in ('order25/candidates.g6','order26/candidates.g6','order27/candidates.g6'):
        C=Counter();X=Counter();t=0
        for l in open(D+f):
            if not l.strip(): continue
            n,E=g6(l.split()[0]);assert not col(n,E);P=props(n,E);t+=1
            for a in ('vcrit','ecrit','cut2','cut3side','flat'): C[a,P[a]]+=1
            X[P['vcrit'],P['ecrit']]+=1
        print(f,t,sorted(C.items(),key=str),dict(X))
