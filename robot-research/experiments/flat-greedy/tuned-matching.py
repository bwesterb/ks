# continuous adversary: random flat structures (base graph of girth >= 5, single rays joined by further pairs up to degree 3),
# embedded by Gauss-Newton, then hill climbing of F over the free angles
import numpy as np, sys, time, itertools
seed,n,T,sec=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]); X=int(sys.argv[5]) if len(sys.argv)>5 else 0
R=np.random.default_rng(seed); sh=3*T-n; si=2*n-3*T
def struct():
    for _ in range(4000):
        deg=[0]*T; A=[set() for _ in range(T)]; E=[]
        P=[(a,b) for a in range(T) for b in range(a)]; R.shuffle(P)
        for a,b in P:
            if len(E)==sh: break
            if deg[a]>2 or deg[b]>2: continue
            D={a};S={a}
            for _ in range(3):
                D={y for x in D for y in A[x]}-S; S|=D
            if b in S: continue
            A[a].add(b);A[b].add(a);deg[a]+=1;deg[b]+=1;E.append((a,b))
        if len(E)<sh: continue
        B=[[] for _ in range(T)]
        for i,(a,b) in enumerate(E): B[a].append(i);B[b].append(i)
        k=sh
        for b in B:
            while len(b)<3: b.append(k);k+=1
        N=[set() for _ in range(n)]
        for b in B:
            for x,y in itertools.permutations(b,2): N[x].add(y)
        ex=[];ok=True
        def can(x,y): return x!=y and y not in N[x] and not N[x]&N[y] and not any(N[z]&N[y] - {x} for z in N[x])
        def add(x,y): N[x].add(y);N[y].add(x);ex.append((x,y))
        for s in range(sh,n):
            if len(N[s])>2: continue
            C=[y for y in range(sh,n) if len(N[y])<3 and can(s,y)] or [y for y in range(n) if can(s,y)]
            if not C: ok=False;break
            add(s,int(R.choice(C)))
        if not ok: continue
        for _ in range(X):
            C=[(x,y) for x in range(n) for y in range(x) if can(x,y)]
            if C: add(*C[int(R.integers(len(C)))])
        return B,N,ex
    return None
def solve(V,I,J,it=40):
    try: return solve0(V,I,J,it)
    except np.linalg.LinAlgError: return None
def solve0(V,I,J,it):
    m=len(I);k=np.arange(m)
    for _ in range(it):
        r=np.concatenate([(V[I]*V[J]).sum(1),((V*V).sum(1)-1)/2]); e=np.abs(r).max()
        if e<1e-11: return V
        if e>1e3: return None
        M=np.zeros((m+n,n,3)); M[k,I]+=V[J]; M[k,J]+=V[I]; M[m+np.arange(n),np.arange(n)]=V
        V=V-np.linalg.lstsq(M.reshape(m+n,3*n),r,rcond=1e-9)[0].reshape(n,3)
    return None
def good(V,N):
    G=np.abs(V@V.T); np.fill_diagonal(G,0)
    if G.max()>.9995: return False
    Z=G<1e-6; np.fill_diagonal(Z,False); return Z.sum()==sum(map(len,N))
def F(V,B,nb,U,basic=False):
    t=np.abs(U@V.T); K=len(U); B=np.array(B)
    c=np.zeros((K,n+1),bool); o=np.argsort(-t,1); k=np.arange(K)
    for j in range(n):
        v=o[:,j]; c[k,v]=~c[k[:,None],nb[v]].any(1); c[:,n]=False
    return (~c[:,B].any(2)).sum(1).mean()
def colourings(B):
    out=[]; k=[0]*n
    for b in B:
        for x in b: k[x]+=1
    order=[0]; seen={0}
    own=[[] for _ in range(n)]
    for i,b in enumerate(B):
        for x in b: own[x].append(i)
    for i in order:
        for x in B[i]:
            for j in own[x]:
                if j not in seen: seen.add(j); order.append(j)
    order+= [i for i in range(T) if i not in seen]
    def rec(j,one,zero):
        if len(out)>60000: return
        if j==T: out.append(one); return
        b=B[order[j]]; h=[x for x in b if x in one]
        if h: rec(j+1,one,zero|set(b)-{h[0]}); return
        for x in b:
            if x not in zero and not any(y in one for y in b): rec(j+1,one|{x},zero|set(b)-{x})
    rec(0,frozenset(),frozenset()); C=np.zeros((len(out),n))
    for i,o in enumerate(out): C[i,list(o)]=1
    C=C[[all(sum(c[x] for x in b)==1 for b in B) for c in C]] if len(C) else C
    return C,np.array(k)
def Rm(V,CK,U):
    C,k,bad=CK; t=(U@V.T)**2; best=(t@(C*k).T).argmax(1); return bad[best].mean()
def pts(K): u=R.normal(size=(K,3)); return u/np.linalg.norm(u,axis=1)[:,None]
t0=time.time(); best=(-1,); tried=emb=0; U=pts(1500)
while time.time()-t0<sec:
    s=struct(); tried+=1
    if s is None: break
    B,N,ex=s; I,J=np.array(sorted({(min(x,y),max(x,y)) for x in range(n) for y in N[x]})).T
    nb=np.full((n,max(map(len,N))),n)
    for x in range(n): nb[x,:len(N[x])]=sorted(N[x])
    C,kk=colourings(B)
    if not len(C): continue
    if len(C)>50000: continue
    EX=[(x,y) for x in range(n) for y in N[x] if y<x and not any(x in b and y in b for b in B)]
    bad=sum(C[:,x]*C[:,y] for x,y in EX); CK=(C,kk,bad); nfree=int((bad==0).sum())
    def obj(V,U): return Rm(V,CK,U)
    V=None
    for _ in range(6):
        V=solve(pts(n),I,J)
        if V is not None and good(V,N): break
        V=None
    if V is None: continue
    emb+=1; f=obj(V,U); st=time.time(); fail=0; step=.3
    while time.time()-t0<sec and fail<40:
        W=solve(V+step*R.normal(size=V.shape)*R.uniform()**3,I,J,15)
        if W is not None and good(W,N):
            g=obj(W,U)
            if g>f: V,f,fail=W,g,0; continue
        fail+=1
    if f>best[0]: best=(f,V,B,nb,len(I),CK,nfree)
if len(best)>1:
    U2=pts(20000); g=F(best[1],best[2],best[3],U2); f=Rm(best[1],best[5],U2); print('MATCH %.3f greedy %.3f'%(f,g),'colourings',len(best[5][0]),'good',best[6],'n',n,'T',T,'pairs',best[4],'extra',X,'structures',tried,'embedded',emb,''); np.save('mat_%d_%d_%d.npy'%(n,T,seed),best[1])
else: print('n',n,'T',T,'extra',X,'structures',tried,'embedded',emb,'none')
