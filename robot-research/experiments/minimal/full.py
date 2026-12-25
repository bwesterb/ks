# motions of real vertex-critical sets with ALL their orthogonal pairs kept.  usage: full.py part parts
import loop; from loop import *
def close_err(V,last,I,J,G0,h):
    best=9;lo,hi=-1.5*h,1.5*h
    for _ in range(5):
        ts=np.linspace(lo,hi,9);es=[]
        for t in ts:
            W=corr(V+t*last.reshape(-1,3),I,J);es.append(9 if W is None else np.abs(np.abs(W@W.T)-np.abs(G0)).max())
        k=int(np.argmin(es));best=min(best,es[k]);w=(hi-lo)/8;lo,hi=ts[k]-w,ts[k]+w
    return best
def trace2(V,F,h0=.04,tmax=30,maxst=6000):
    n=len(V);I=np.array([a for a,b in F]);J=np.array([b for a,b in F]);es=np.eye(n,dtype=bool);es[I,J]=es[J,I]=True;t0=time.time()
    d,k,_=tangent(V,I,J,None)
    if d is None: return 'rigid',{}
    G0=V@V.T;last=d;h=h0;new={};mina=9;away=0;L=0;R=dict(dim=k);mo=0
    for st in range(maxst):
        R.update(new=new,mina=mina,L=L,emax=away,st=st)
        if time.time()-t0>tmax: return 'time',R
        W=corr(V+h*last.reshape(n,3),I,J)
        if W is None or not .5*h<np.linalg.norm(W-V)<1.5*h:
            h/=2
            if h<1e-6: return 'stuck',R
            continue
        dd,_,g=tangent(W,I,J,last)
        if dd@last<.97 and h>1e-5: h/=2;continue
        G=W@W.T;H=V@V.T
        for i,j in zip(*np.where((G*H<0)&~es)):
            if i<j: new[int(i),int(j)]=new.get((int(i),int(j)),0)+1
        a=float(np.arccos(min(1,(np.abs(G)-np.eye(n)).max())));L+=float(np.linalg.norm(W-V))
        if a<mina: mina=a
        if a<.004 or (a<.12 and (lambda q:q is not None)(qq(W,F,a))): R['mina']=min(mina,a);return 'coincide',R
        e=np.abs(np.abs(G)-np.abs(G0)).max();away=max(away,e)
        if k==1 and away>.02 and e<1.2*h and L>5*h:
            c=close_err(W,dd,I,J,G0,h)
            if c<1e-3: R.update(new=new,mina=mina,L=L,emax=away,cl=c);return 'closed',R
        V=W;last=dd;h=min(h0,h*1.4)
    return 'long',R
def qq(W,F,a):
    n=len(W);c_,q=classes(W,np.cos(max(1.05*a,.01)));Q=quotient(W,F,c_,q) if q<n else None
    return Q if Q is not None and np.abs(np.abs(Q@Q.T)-np.eye(q)).max()<1+1e-9 else None
if __name__=='__main__':
    p,P=int(sys.argv[1]),int(sys.argv[2]);Z=np.load('real46.npz');keys=sorted(Z.files)[p::P];S=collections.Counter();out=[];t0=time.time()
    for q,k in enumerate(keys):
        if time.time()-t0>85: S['UNFINISHED after']=q;break
        V=nrm(Z[k]);n=len(V);E=orth(V);I=np.array([a for a,b in E]);J=np.array([b for a,b in E]);K=kernel(V,I,J)
        if len(K)<=3: S['rigid']+=1;continue
        ok=None
        for _ in range(3):
            d=(np.random.default_rng(q+_).standard_normal(len(K))@K).reshape(n,3);d/=np.abs(d).max();W=corr(V+.05*d,I,J,30)
            if W is not None and np.abs(np.abs(W@W.T)-np.abs(V@V.T)).max()>1e-3: ok=W;break
        if ok is None: S['infinitesimal only']+=1;continue
        r,D=trace2(ok,E);ev=len(D.get('new',()));S[r,'dim',D.get('dim'),'new pair' if ev else 'NO new pair']+=1;out.append((k,n,E,ok,r,D))
        if r!='coincide' and not ev: print(k,n,len(E),r,{a:b for a,b in D.items()},flush=True)
    pickle.dump(out,open('full.%d.pkl'%p,'wb'));print('SUM',dict(S))
