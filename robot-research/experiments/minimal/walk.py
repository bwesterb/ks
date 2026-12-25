# search: move a flexible system; at every new orthogonal pair or coincidence reduce to a vertex-critical set; continue with the smallest
from full import *
def events(V,F,rng,tmax=6,h0=.06):
    n=len(V);I=np.array([a for a,b in F]);J=np.array([b for a,b in F]);es=np.eye(n,dtype=bool);es[I,J]=es[J,I]=True;t0=time.time()
    d,k,_=tangent(V,I,J,None)
    if d is None: return
    if k>1: 
        K=kernel(V,I,J);d=rng.standard_normal(len(K))@K;R=np.stack([np.cross(np.eye(3)[c],V).ravel() for c in range(3)],1);R,_=np.linalg.qr(R);d=d-R@(R.T@d);d/=np.linalg.norm(d)
    last=d*rng.choice([-1,1]);h=h0;G0=V@V.T;away=0;L=0
    while time.time()-t0<tmax:
        W=corr(V+h*last.reshape(n,3),I,J)
        if W is None or not .5*h<np.linalg.norm(W-V)<1.5*h:
            h/=2
            if h<1e-4: return
            continue
        dd,_,g=tangent(W,I,J,last)
        if dd@last<.95 and h>1e-3: h/=2;continue
        G=W@W.T;H=V@V.T;L+=h
        a=float(np.arccos(min(1,(np.abs(G)-np.eye(n)).max())))
        if a<.12:
            Q=qq(W,F,a)
            if Q is not None: yield 'coincidence',Q;return
        for i,j in zip(*np.where((G*H<0)&~es)):
            if i<j:
                X=corr(V+h*last.reshape(n,3)*abs(H[i,j])/(abs(H[i,j])+abs(G[i,j])),np.append(I,i),np.append(J,j),30)
                if X is not None: yield 'pair',X
        e=np.abs(np.abs(G)-np.abs(G0)).max();away=max(away,e)
        if k==1 and away>.05 and e<.8*h: return
        V=W;last=dd;h=min(h0,h*1.4)
if __name__=='__main__':
    sd,T,NM=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]);Z=np.load('real46.npz');rng=np.random.default_rng(sd);keys=[k for k in Z.files if len(Z[k])<=NM];t0=time.time();S=collections.Counter();best=collections.Counter();res=[]
    while time.time()-t0<T:
        k=keys[rng.integers(len(keys))];V=nrm(Z[k]);fail=0;tr=[len(V)]
        while fail<12 and time.time()-t0<T:
            F=ecrit(len(V),orth(V),int(rng.integers(1<<40)))
            if F is None: break
            X=nrm(V);I=np.array([a for a,b in F]);J=np.array([b for a,b in F]);K=kernel(X,I,J)
            if len(K)<=3: S['rigid']+=1;fail+=1;continue
            d=(rng.standard_normal(len(K))@K).reshape(-1,3);d/=np.abs(d).max();W=corr(X+.05*d,I,J,30)
            if W is None or np.abs((W@W.T)-(X@X.T)).max()<1e-3: S['no motion']+=1;fail+=1;continue
            C=[]
            for t,Y in events(W,F,rng):
                S[t]+=1;Y=dedupe(Y)
                for _ in range(4):
                    U=vcrit(Y,int(rng.integers(1<<40)))
                    if U is not None: C.append((len(U),rng.random(),t,U))
            if not C: fail+=1;continue
            m=min(C,key=lambda c:c[:2])
            if m[0]<len(V): fail=0;S['down by',m[2]]+=1;V=m[3];tr.append(m[0])
            else:
                fail+=1
                if m[0]==len(V): V=m[3]
        best[tr[-1]]+=1;res.append((k,tr,V))
        if tr[-1]<=32: print(k,tr,'pairs',len(orth(V)),flush=True)
    pickle.dump(res,open('walk.%d.pkl'%sd,'wb'));print('SUM',dict(S),'\nFINAL',sorted(best.items()))
