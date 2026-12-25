# trace the whole one-parameter motion of an edge-critical graph until it closes; events: coincidences, new orthogonal pairs
import os; os.environ['OPENBLAS_NUM_THREADS']='1'
from flex3 import *
import pickle
def tangent(V,I,J,last):
    M=jac(V,I,J);s,W=np.linalg.eigh(M.T@M);k=int((s<1e-10).sum());K=W[:,:max(k,4)];n=len(V)
    R=np.stack([np.cross(np.eye(3)[c],V).ravel() for c in range(3)],1);R,_=np.linalg.qr(R);K=K-R@(R.T@K)
    U,sv,_=np.linalg.svd(K,full_matrices=False);D=U[:,sv>1e-4]        # motions modulo rotations
    if last is None: d=D[:,0] if D.shape[1] else None
    else: d=D@(D.T@last)
    return (None if d is None else d/np.linalg.norm(d)),D.shape[1],s[3]
def trace(V,F,h0=.04,maxst=4000,tmax=20):
    n=len(V);I=np.array([a for a,b in F]);J=np.array([b for a,b in F]);es=np.eye(n,dtype=bool);es[I,J]=es[J,I]=True;t0=time.time()
    d,k,_=tangent(V,I,J,None)
    if d is None: return 'rigid',{}
    if k>1: return 'dim%d'%k,{}
    V0=V;G0=V@V.T;d0=d;last=d;h=h0;co=[];new=set();mina=9;away=False;L=0;pa=None;V1=V;ang=[]
    for st in range(maxst):
        if time.time()-t0>tmax: return 'time',dict(co=co,new=new,mina=mina,L=L)
        W=corr(V+h*last.reshape(n,3),I,J)
        if W is None or np.linalg.norm(W-V)>1.5*h or np.linalg.norm(W-V)<.5*h:
            h/=2
            if h<1e-5: return 'stuck',dict(co=co,new=new,mina=mina,L=L)
            continue
        dd,k,g=tangent(W,I,J,last)
        if dd@last<.97 and h>1e-4: h/=2;continue
        G=W@W.T;H=V@V.T
        for i,j in zip(*np.where((G*H<0)&~es)):
            if i<j: new.add((int(i),int(j)))
        A=np.abs(G)-np.eye(n);m=A.max();x,y=divmod(int(A.argmax()),n);a=float(np.arccos(min(1,m)));mina=min(mina,a);ang.append(a)
        if a<.15:
            c_,q=classes(W,np.cos(max(1.05*a,.01)));Q=quotient(W,F,c_,q) if q<n else None
            if Q is not None and np.abs(np.abs(Q@Q.T)-np.eye(q)).max()<1+1e-9: co.append((x,y,round(a,3)));return 'coincide',dict(co=co,Q=Q,L=L,new=new,mina=mina)
        L+=float(np.linalg.norm(W-V))
        # closed when congruent to the start (up to signs) with the same direction
        e=np.abs(np.abs(G)-np.abs(G0)).max()
        if e>.05: away=True
        if away and e<.8*h: return 'closed',dict(co=co,new=new,mina=mina,L=L,steps=st)
        V=W;last=dd;h=min(h0,h*1.4)
    return 'long',dict(co=co,new=new,mina=mina,L=L)
if __name__=='__main__':
    sd=int(sys.argv[1]);T=float(sys.argv[2]);NM=int(sys.argv[3]);Z=np.load('real46.npz');rng=np.random.default_rng(sd);keys=[k for k in Z.files if len(Z[k])<=NM];rng.shuffle(keys);t0=time.time();S=collections.Counter();out=[]
    for k in keys:
        if time.time()-t0>T: break
        V=nrm(Z[k]);n=len(V);F=ecrit(n,orth(V),int(rng.integers(1<<40)));I=np.array([a for a,b in F]);J=np.array([b for a,b in F]);K=kernel(V,I,J)
        if len(K)<=3: S['rigid']+=1;continue
        d=(rng.standard_normal(len(K))@K).reshape(n,3);d/=np.abs(d).max();W=corr(V+.05*d,I,J,30)
        if W is None or np.abs((W@W.T)-(V@V.T)).max()<1e-3: S['no motion found']+=1;continue
        r,D=trace(W,F);S[r]+=1
        if r!='coincide' and not r.startswith('dim'): out.append((k,n,F,W,r,D));print(k,n,len(F),r,'new pairs',len(D.get('new',())),'min angle %.3f'%D.get('mina',9),'length %.1f'%D.get('L',0),flush=True)
        elif r=='coincide': S['new pair first' if D['new'] else 'no new pair before']+=1
        else: out.append((k,n,F,W,r,D))
    pickle.dump(out,open('loop.%d.pkl'%sd,'wb'));print(dict(S))
