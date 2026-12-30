"""Find short virtual K4s and test their forced overlap. Standard Python 3."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip

root=Path(__file__).resolve().parents[2]

def graph(s):
    d=[ord(c)-63 for c in s]
    if d[0]<63:
        n=d[0]; d=d[1:]
    else:
        n=4096*d[1]+64*d[2]+d[3]; d=d[4:]
    bits=iter(x>>j&1 for x in d for j in range(5,-1,-1))
    A=[set()for _ in range(n)]
    for j in range(n):
        for i in range(j):
            if next(bits):A[i].add(j);A[j].add(i)
    return A

def edge(u,v):
    return min(u,v),max(u,v)

def witnesses(A):
    F={}
    for c,N in enumerate(A):
        for a,b in combinations(sorted(N),2):
            if b not in A[a]:continue
            for p in A[a]-{b,c}:
                for q in A[b]-{a,c,p}-A[p]:
                    F.setdefault(edge(p,q),{})[c]=frozenset([a,b])
    W={}
    for e,options in F.items():
        for c,d in combinations(sorted(options),2):
            if d in A[c] and len(set(e)|{c,d}|options[c]|options[d]) == 8:
                W.setdefault(e,[]).append((frozenset([c,d]),options[c]|options[d]))
    return W

def classify(A):
    W=witnesses(A)
    V=[set(a) for a in A]
    for i,j in W:
        V[i].add(j); V[j].add(i)
    seen=set()
    count=0
    for i,N in enumerate(V):
        for j in N:
            if j<=i:continue
            for r,s in combinations(sorted(v for v in N&V[j] if v>j),2):
                if s not in V[r]:continue
                T={i,j,r,s}
                E=set(combinations(sorted(T),2))
                if not E<=W.keys():return 'orthogonal'
                if seen&E:return 'shared edge'
                seen.update(E)
                axes=set();faces=set()
                for e in E:
                    if len(W[e])!=1:return 'multiple gadgets'
                    ax,fa=W[e][0]
                    axes.update(ax);faces.update(fa)
                if len(axes)!=3 or len(faces)!=6 or len(axes|faces|T)!=13:
                    return 'overlap'
                if not all(x in A[y] for x,y in combinations(axes,2)):
                    return 'missing axis edge'
                count+=1
    return count

def run(path,limit=None):
    standard=gzip.open if path.suffix=='.gz' else open
    with standard(path,'rt')as f:
        print(path.parent.name,path.name,Counter(classify(graph(s.split()[0]))for i,s in enumerate(f) if not limit or i<limit),flush=True)

if __name__=='__main__':
    for name in ['real','eleven','angle-passes']:
        run(root/'experiments/interval-test'/(name+'.g6'))
    for i in [25,26,27]:
        run(root/'data'/('order%d'%i)/'candidates.g6')
    run(root/'data/order28/candidates.g6.gz',3000)
