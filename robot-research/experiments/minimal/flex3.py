# flex.py in.npz seconds seed nmax : start from real sets; edge-critical subgraph G'; if G' flexes, move along the flex
# (pulling a random pair together) until rays coincide; collapse, vertex-critical reduction; go on with the smaller set.
from common import *
import ctypes,time,collections
L=ctypes.CDLL('./libk.so')
def arr(E): return (ctypes.c_int*(2*len(E)))(*[x for e in E for x in e])
def vcrit(V,seed):
    E=orth(V);n=len(V);o=(ctypes.c_char*n)()
    k=L.vcrit(n,len(E),arr(E),ctypes.c_ulong(seed),o)
    return V[[i for i in range(n) if o[i]!=b'\0']] if k else None
def ecrit(n,E,seed):
    o=(ctypes.c_char*len(E))();k=L.ecrit(n,len(E),arr(E),ctypes.c_ulong(seed),o)
    return [e for i,e in enumerate(E) if o[i]!=b'\0'] if k else None
def jac(V,I,J):
    m=len(I);n=len(V);M=np.zeros((m+n,3*n));r=np.arange(m)
    for c in range(3): M[r,3*I+c]=V[J,c];M[r,3*J+c]=V[I,c];M[m+np.arange(n),3*np.arange(n)+c]=V[:,c]
    return M
def corr(V,I,J,it=6):
    for _ in range(it):
        r=np.concatenate([(V[I]*V[J]).sum(1),((V*V).sum(1)-1)/2])
        if np.abs(r).max()<1e-14: return V
        M=jac(V,I,J);s,W=np.linalg.eigh(M.T@M);k=s>1e-9;V=V-(W[:,k]@((W[:,k].T@(M.T@r))/s[k])).reshape(-1,3)
    r=np.concatenate([(V[I]*V[J]).sum(1),((V*V).sum(1)-1)/2])
    return V if np.abs(r).max()<1e-12 else None
def kernel(V,I,J):
    M=jac(V,I,J);s,W=np.linalg.eigh(M.T@M);return W[:,s<1e-10].T
def classes(V,t):
    G=np.abs(V@V.T);n=len(V);c=[-1]*n;k=0
    for i in range(n):
        if c[i]<0:
            for j in range(i,n):
                if c[j]<0 and G[i,j]>t: c[j]=k
            k+=1
    return c,k
def quotient(V,E,c,k):
    """identify classes, re-solve"""
    n=len(V);R=[c.index(i) for i in range(k)];W=V[R].copy()
    F=sorted({(min(c[a],c[b]),max(c[a],c[b])) for a,b in E})
    if any(a==b for a,b in F): return None
    I=np.array([a for a,b in F]);J=np.array([b for a,b in F]);W=corr(W,I,J,40);return W
def flex(V,E,rng,steps=160,h0=0.09):
    n=len(V);I=np.array([a for a,b in E]);J=np.array([b for a,b in E]);es=set(E)
    K=kernel(V,I,J)
    if len(K)<=3: return 'rigid',None
    V=nrm(V);r_=rng.standard_normal(len(K));D=(r_@K).reshape(n,3);G0=V@V.T;R=np.abs(D@V.T+V@D.T)/np.sqrt(np.maximum(1-G0**2,1e-9))
    P=[(i,j) for i in range(n) for j in range(i+1,n) if (i,j) not in es and R[i,j]>1e-6*np.abs(D).max()]
    if not P: return 'rigid',None
    w=np.array([abs(G0[i,j])**3+.02 for i,j in P]);x,y=P[rng.choice(len(P),p=w/w.sum())]
    # remove rotations: fine to keep them, the gradient of an inner product is orthogonal to them
    last=None;h=h0
    for st in range(steps):
        g=np.zeros((n,3));c=V[x]@V[y];s=1 if c>=0 else -1
        g[x]=s*(V[y]-c*V[x]);g[y]=s*(V[x]-c*V[y]);d=K.T@(K@g.ravel());q=np.linalg.norm(d)
        if q<1e-5: 
            if last is None: return 'fixedpair',None
            d=last;q=np.linalg.norm(d)   # pair at an extremum: go straight on
        d=d/np.abs(d).max()
        W=corr(V+h*d.reshape(n,3),I,J)
        if W is None or np.abs(W-V).max()>4*h:
            h/=2
            if h<1e-3: return 'stuck',None
            continue
        last=d;V=W;h=min(h0,h*1.3)
        G=np.abs(V@V.T)-np.eye(n);m=G.max()
        if m>np.cos(0.16):
            for t in (0.03,0.08,0.16):
                c_,k=classes(V,np.cos(t))
                if k<n:
                    Q=quotient(V,E,c_,k)
                    if Q is not None and np.abs(np.abs(Q@Q.T)-np.eye(k)).max()<1+1e-9: return 'collapse',Q
        K=kernel(V,I,J)
        if len(K)<=3: return 'becamerigid',V
    return 'long',V
def dedupe(V):
    c,k=classes(nrm(V),1-1e-11);return nrm(V)[[c.index(i) for i in range(k)]]
if __name__=='__main__':
    Z=np.load(sys.argv[1]);T=float(sys.argv[2]);rng=np.random.default_rng(int(sys.argv[3]));NM=int(sys.argv[4])
    keys=[k for k in Z.files if len(Z[k])<=NM];t0=time.time();C=collections.Counter();best=collections.Counter();out=open('flex.%s.txt'%sys.argv[3],'w')
    while time.time()-t0<T:
        k0=keys[rng.integers(len(keys))];V=nrm(Z[k0]);fails=0;tr=[len(V)]
        while fails<(8 if len(tr)==1 else 40) and time.time()-t0<T:
            E=orth(V);F=ecrit(len(V),E,int(rng.integers(1<<40)))
            if F is None: C['BADGRAPH']+=1;break
            for _ in range(5):
                r,W=flex(V,F,rng);C[r]+=1
                if r not in('fixedpair','stuck'): break
            if W is None: fails+=1;continue
            W=dedupe(W);U=vcrit(W,int(rng.integers(1<<40)))
            if U is None: C['notKS']+=1;fails+=1;continue
            if len(U)<len(V) or (len(U)==len(V) and rng.random()<.7):
                if len(U)<len(V): fails=0
                else: fails+=1
                V=U;tr.append(len(V))
                if len(U)<=34: out.write(json.dumps([k0,len(U),len(orth(U)),U.tolist()])+'\n');out.flush()
            else: fails+=1
        best[tr[-1]]+=1;C['runs']+=1
        if C['runs']<=12 or C['runs']%50==0: print(k0,tr,dict(C),flush=True)
    print('END',dict(C),'final sizes',sorted(best.items()))
