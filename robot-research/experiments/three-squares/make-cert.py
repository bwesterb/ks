"""make-cert.py FILE PART PARTS [R] [path] > OUT.jsonl : proofs in whole numbers that a graph is not embeddable.

Needs numpy and scipy.  FILE has one graph6 per line; with R lines "order graph6 a,b,c", and the rays a,b,c are
left out.  c(x,y) = squared cosine.  Rows used, each times a whole number:
  0  c(v,a)+c(v,b)+c(v,c)  = 1   a,b,c a base
  1  c(u,v)+c(u,w)+c(v,w) <= 1   a base a,b,c with u, v, w orthogonal to a, b, c in turn
  2  c(p,q)+c(p,b)+c(a,q) >= 1   right angles p-a, a-b, b-q   (only with the word path)
Independent check: check-cert.py."""
import sys,json,numpy as np
from itertools import product
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,hstack,vstack
def graph(s):
    n=ord(s[0])-63; b=[(ord(c)-63)>>i&1 for c in s[1:] for i in (5,4,3,2,1,0)]; A=[set() for _ in range(n)]; p=0
    for j in range(n):
        for i in range(j):
            if b[p]: A[i].add(j); A[j].add(i)
            p+=1
    return n,A
def cert(V,A,path):
    V=sorted(V); T=[(a,b,c) for a in V for b in V if b in A[a] and b>a for c in V if c>b and c in A[a] and c in A[b]]; S=set(V)
    ix={}; k=lambda u,v:ix.setdefault((u,v) if u<v else (v,u),len(ix))
    rows=[]                       # (kind, pairs): kind 0 '=1', 1 '<=1', 2 '>=1'
    for t in T:
        for v in V:
            if v not in t: rows.append((0,[(v,x) for x in t],[v,*t]))
        for u,v,w in product(*[(A[x]&S)-set(t) for x in t]):
            if len({u,v,w})==3: rows.append((1,[(u,v),(u,w),(v,w)],[*t,u,v,w]))
    if path:
        for a in V:
            for b in A[a]&S:
                if a<b:
                    for p in (A[a]&S)-{b}:
                        for q in (A[b]&S)-{a,p}: rows.append((2,[(p,q),(p,b),(a,q)],[p,a,b,q]))
    name=[x[2] for x in rows]; rows=[(kd,[k(*p) for p in P if p[1] not in A[p[0]]]) for kd,P,_ in rows]; N=len(ix); M=len(rows)
    sg=[(j,1) for j,(kd,_) in enumerate(rows) if kd!=1]+[(j,-1) for j,(kd,_) in enumerate(rows) if kd!=2]
    I=[i for q,(j,s) in enumerate(sg) for i in rows[j][1]]; J=[q for q,(j,s) in enumerate(sg) for i in rows[j][1]]; X=[s for q,(j,s) in enumerate(sg) for i in rows[j][1]]
    G=coo_matrix((X,(I,J)),shape=(N,len(sg))); top=coo_matrix(np.array([[-s for j,s in sg]]))
    r=linprog(np.ones(len(sg)),A_ub=vstack([G,top]).tocsr(),b_ub=np.r_[np.zeros(N),-1.],bounds=(0,None),method='highs')
    if r.status!=0: return None
    for den in (1,12,1000,10**6):
        m=[0]*M
        for (j,s),x in zip(sg,r.x): m[j]+=s*int(round(x*den*(1 if den>12 else 1)))
        # exact check in whole numbers: multipliers, signs, residue bounded by c<=1
        res=[0]*N; tot=0
        for (kd,P),x in zip(rows,m):
            if (kd==1 and x>0) or (kd==2 and x<0): raise SystemExit('sign')
            tot+=x
            for i in P: res[i]+=x
        if tot>sum(x for x in res if x>0): return [[kd]+nm+[x] for (kd,_),nm,x in zip(rows,name,m) if x]
    return 'round'
if __name__=='__main__':
    f,me,of=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R='R' in sys.argv[4:]; path='path' in sys.argv[4:]; ok=n0=0
    for i,l in enumerate(open(f)):
        if i%of!=me: continue
        w=l.split(); g=w[1] if R else w[0]; n,A=graph(g); V=set(range(n)); out=[]
        if R: out=sorted(map(int,w[2].split(','))); V-=set(out)
        c=cert(V,A,path); n0+=1; c=None if c=='round' else c; ok+=c is not None
        print(json.dumps({'g6':g,'without':out,'rows':c}))
    print(f,'graphs',n0,'certificates',ok,file=sys.stderr)
