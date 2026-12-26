import numpy as np, ctypes, time, sys, os
from scipy.optimize import linprog
from scipy.spatial import cKDTree
H=os.path.dirname(os.path.abspath(__file__))
L=ctypes.CDLL(H+'/pk.so'); D=ctypes.POINTER(ctypes.c_double); I=ctypes.POINTER(ctypes.c_int)
L.peaks.argtypes=[ctypes.c_int,D,ctypes.c_int,ctypes.c_double,ctypes.c_int,D,D,I,I,I,D]; L.fone.restype=ctypes.c_double
d=lambda a:a.ctypes.data_as(D); ii=lambda a:a.ctypes.data_as(I)
def setgrid(n):
    i=np.arange(n)+.5; z=i/n; ph=i*np.pi*(3-5**.5); s=np.sqrt(1-z*z)
    p=np.c_[s*np.cos(ph),s*np.sin(ph),z]
    t=cKDTree(np.r_[p,-p]); _,q=t.query(p,9); q=np.ascontiguousarray(q[:,1:]%n).astype(np.int32)
    p=np.ascontiguousarray(p); L.setgrid(n,d(p),ii(q))
setgrid(5000)
def peaks(R,mode=1,margin=.1,cap=400):
    R=np.ascontiguousarray(R); T=len(R)
    v=np.zeros(cap);U=np.zeros((cap,3));na=np.zeros(cap,np.int32);ab=np.zeros((cap,3),np.int32);ar=ab.copy();al=np.zeros((cap,3))
    m=L.peaks(T,d(R),mode,margin,cap,d(v),d(U),ii(na),ii(ab),ii(ar),d(al))
    return v[:m],U[:m],na[:m],ab[:m],ar[:m],al[:m]
def rows(R,P):
    # d val / d omega : x=<u,v>^2, dv = w x v ; <u,w x v> = w.(v x u)
    v,U,na,ab,ar,al=P; T=len(R); G=np.zeros((len(v),T,3))
    for j in range(3):
        rv=R[ab[:,j],ar[:,j]]; x=(rv*U).sum(1)
        np.add.at(G,(np.arange(len(v)),ab[:,j]),(2*al[:,j]*x)[:,None]*cr(rv,U))
    return G.reshape(len(v),-1)
def rot(R,w):
    w=w.reshape(-1,3); a=np.linalg.norm(w,axis=1)+1e-300; k=w/a[:,None]
    c=np.cos(a)[:,None,None]; s=np.sin(a)[:,None,None]; K=np.repeat(k[:,None],3,1)
    return R*c+cr(K.reshape(-1,3),R.reshape(-1,3)).reshape(-1,3,3)*s+K*((K*R).sum(2,keepdims=True))*(1-c)
def basis(v):
    a=np.eye(3)[np.argmin(abs(v))]; e=np.cross(v,a); e/=np.linalg.norm(e); return e,np.cross(v,e)
def cr(a,b):
    return np.stack([a[:,1]*b[:,2]-a[:,2]*b[:,1],a[:,2]*b[:,0]-a[:,0]*b[:,2],a[:,0]*b[:,1]-a[:,1]*b[:,0]],1)
def links(R,M):
    # M: list of (b,i,c,j). residual and jacobian
    T=len(R); m=len(M); Q=np.asarray(M,int).reshape(-1,4); b,c=Q[:,0],Q[:,2]
    v=R[b,Q[:,1]]; w=R[c,Q[:,3]]; w=w*np.where((v*w).sum(1)>=0,1.,-1.)[:,None]
    u=v+w; u/=np.sqrt((u*u).sum(1))[:,None]
    a=np.eye(3)[abs(u).argmin(1)]; e=cr(u,a); e/=np.sqrt((e*e).sum(1))[:,None]; f=cr(u,e)
    J=np.zeros((2*m,T,3)); r=np.zeros(2*m); k=np.arange(m)
    for q,x in enumerate((e,f)):
        r[2*k+q]=(x*(v-w)).sum(1); J[2*k+q,b]+=cr(v,x); J[2*k+q,c]-=cr(w,x)
    return r,J.reshape(2*m,3*T)
def project(R,M,tol=1e-13,itmax=40):
    if not M: return R,0.
    for it in range(itmax):
        r,J=links(R,M)
        if abs(r).max()<tol: break
        w=np.linalg.lstsq(J,-r,rcond=1e-7)[0]; n=abs(w).max()
        if n>.3: w*=.3/n
        R=rot(R,w)
    r,_=links(R,M); return R,abs(r).max()
def null(R,M):
    n=3*len(R)
    if not M: return np.eye(n)
    r,J=links(R,M); u,s,vt=np.linalg.svd(J); k=(s>1e-7).sum(); return vt[k:].T
def solve(R,M,goal=-1e-6,itmax=60,tr=.05,margin=.12,mode=1,tol=1e-9,trmin=1e-9,stall=8,log=None):
    """minimise g subject to the merges M; stop when g<=goal"""
    P=peaks(R,mode,margin); g=P[0].max(); hist=[g]
    for it in range(itmax):
        if g<=goal or tr<trmin: break
        N=null(R,M); A=rows(R,P)@N; k=N.shape[1]
        c=np.zeros(k+1); c[-1]=1
        res=linprog(c,A_ub=np.c_[A,-np.ones(len(A))],b_ub=-P[0],bounds=[(-tr,tr)]*k+[(None,None)],method='highs-ds')
        if res.x is None: tr*=.3; continue
        pred=g-res.x[-1]
        if pred<tol*.01: break
        R2=rot(R,N@res.x[:k]); R2,e=project(R2,M)
        P2=peaks(R2,mode,margin); g2=P2[0].max()
        if log: print(it,g,g2,pred,tr,len(A),file=log)
        if e<1e-10 and g2<g-.02*pred:
            q=(g-g2)/pred; R,P,g=R2,P2,g2
            if q>.6: tr=min(tr*1.7,.2)
            elif q<.2: tr*=.5
        else: tr*=.35
        hist.append(g)
        if len(hist)>stall and hist[-stall-1]-g<max(1e-4*0,0.01*abs(g-min(goal,0))) : break
    return R,g
def rnd(T,rng):
    R=[]
    for _ in range(T):
        q,_=np.linalg.qr(rng.normal(size=(3,3))); R.append(q)
    return np.array(R)
def rays(R,tol=1e-7):
    X=R.reshape(-1,3); lab=-np.ones(len(X),int); n=0
    for i in range(len(X)):
        if lab[i]<0:
            lab[(1-abs(X@X[i])<tol**2+1e-15)&(lab<0)]=n; n+=1
    return n,lab.reshape(-1,3)
