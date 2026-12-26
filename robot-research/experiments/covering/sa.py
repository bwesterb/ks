from lib import *
import pickle
GOAL=1e-8
def links_of(lab):
    seen={}; M=[]
    for b in range(len(lab)):
        for i in range(3):
            l=lab[b,i]
            if l in seen: M.append((*seen[l],b,i))
            else: seen[l]=(b,i)
    return M
def relab(lab):
    _,q=np.unique(lab,return_inverse=True); return q.reshape(-1,3)
def coinc(R,lab,tol=1e-6):
    # exact coincidences that appeared by themselves become links
    X=R.reshape(-1,3); C=abs(X@X.T); l=lab.reshape(-1).copy()
    for i,j in zip(*np.where(np.triu(1-C<tol**2/2+1e-15,1))):
        if l[i]!=l[j] and i//3!=j//3: l[l==l[j]]=l[i]
    return relab(l.reshape(-1,3))
def evalcover(R):
    """full check: grid peaks and arrangement vertices"""
    return max(peaks(R,3,.02)[0].max(),peaks(R,1,.3)[0].max())
def relax(R,lab,itmax=40):
    M=links_of(lab); R,e=project(R,M)
    if e>1e-9: return R,9.
    R,g=solve(R,M,goal=GOAL,itmax=itmax,tr=.05)
    if g<.01:
        h=evalcover(R)
        if h>GOAL*3: R,g=solve(R,M,goal=GOAL,itmax=itmax,tr=.02,mode=3)
        else: g=h
    return R,g
def fresh(R,lab,b): lab=lab.copy(); m=lab.max()+1; lab[b]=[m,m+1,m+2]; return lab
def frame(v,phi):
    e,f=basis(v); return np.array([v,np.cos(phi)*e+np.sin(phi)*f,-np.sin(phi)*e+np.cos(phi)*f])
def move(R,lab,rng):
    T=len(R); R=R.copy(); lab=lab.copy(); X=R.reshape(-1,3); q=rng.random()
    if q<.35: # merge a near pair, nearer ones likelier
        C=abs(X@X.T); L=lab.reshape(-1); i,j=np.where(np.triu(L[:,None]!=L[None],1)); a=np.degrees(np.arccos(np.clip(C[i,j],0,1)))
        k=np.argsort(a)[:min(len(a),200)]; a=a[k]; sc=rng.choice([2,5,12]); w=np.exp(-a/sc); 
        k=k[rng.choice(len(k),p=w/w.sum())]; lab[lab==L[j[k]]]=L[i[k]]
        if any(len(set(x))<3 for x in lab): return None
        return R,relab(lab)
    if q<.47: # perturb everything
        return rot(R,rng.normal(size=(T,3))*rng.choice([.02,.06,.12])),lab
    b=rng.integers(T); 
    if q<.57: lab=fresh(R,lab,b); R[b]=rot(R[b:b+1],rng.normal(size=(1,3))*.1)[0]; return R,relab(lab)   # free one base
    lab=fresh(R,lab,b); o=np.array([c for c in range(T) if c!=b])
    if q<.65: R[b]=rnd(1,rng)[0]; return R,relab(lab)
    i=rng.choice(o)*3+rng.integers(3); L=lab.reshape(-1)
    if q<.80: # base through an existing ray
        R[b]=frame(X[i],rng.random()*np.pi/2); lab[b,0]=L[i]; return R,relab(lab)
    # base through two (nearly) orthogonal existing rays; third may coincide too
    C=abs(X@X[i]); ok=[j for j in range(3*T) if j//3!=b and C[j]<np.sin(np.radians(rng.choice([.01,3,8]))) and j//3!=i//3]
    if not ok: return None
    j=ok[rng.integers(len(ok))]; w=X[j]-X[i]*(X[i]@X[j]); w/=np.linalg.norm(w)
    z=np.cross(X[i],w); R[b]=[X[i],w,z]; lab[b]=[L[i],L[j],lab.max()+1]
    C=abs(X@z); C[3*b:3*b+3]=0; k=C.argmax()
    if C[k]>np.cos(np.radians(4)) and L[k] not in lab[b]: lab[b,2]=L[k]
    if len(set(map(tuple,np.sort(lab,1))))<T: return None
    return R,relab(lab)
def nr(lab): return lab.max()+1
if __name__=='__main__':
    T=int(sys.argv[1]); seed=int(sys.argv[2]); tmax=float(sys.argv[3]); ep=float(sys.argv[4]) if len(sys.argv)>4 else 120.
    ST=np.load(sys.argv[5]) if len(sys.argv)>5 else None; tag=sys.argv[6] if ST is not None else ''
    if ST is not None: ST=ST.reshape(-1,T,3,3)
    t0=time.time(); best={}; run=0; gm={}; gR={}
    fn='cov_T%d_s%d%s.pkl'%(T,seed,tag)
    while time.time()-t0<tmax:
        rng=np.random.default_rng([T,seed,run]); run+=1; t1=time.time(); lab=np.arange(3*T).reshape(-1,3); R,g=relax(rnd(T,rng),lab)
        if ST is not None:
            R=ST[rng.integers(len(ST))]; lab=relab(rays(R,1e-6)[1]); R,g=relax(R,lab); print('start: rays',nr(lab),'g',g)
        mu=.12; hits=0; E=np.degrees(g)+mu*nr(lab); n=0; rb=99; moves=0
        while time.time()-t1<ep:
            fr=(time.time()-t1)/ep; temp=.25*(1-fr)+.02
            m=move(R,lab,rng); 
            if m is None: continue
            S,l2=m; S,h=relax(S,l2); moves+=1
            if h>1: continue
            if h<1e-7: l2=coinc(S,l2)
            F=np.degrees(h)+mu*nr(l2)
            if h<gm.get(nr(l2),9)-1e-9 and h<.02:
                h2=evalcover(S)
                if h2<gm.get(nr(l2),9): gm[nr(l2)]=h2; gR[nr(l2)]=S.copy()
            if F<=E or rng.random()<np.exp((E-F)/temp): R,lab,g,E=S,l2,h,F
            cur=g<1e-7; hits=.9*hits+.1*cur
            if moves%15==0:
                mu=np.clip(mu*(1.12 if hits>.4 else .9 if hits<.1 else 1),.015,.5); E=np.degrees(g)+mu*nr(lab)
            if h<1e-7:
                k=rays(S,1e-6)[0]; rb=min(rb,k)
                if k not in best or len(best[k])<50: best.setdefault(k,[]).append(S.copy())
        print('T',T,'seed',seed,'run',run-1,'moves',moves,'least rays of a cover',rb,'final n',nr(lab),'g %.4f mu %.3f'%(np.degrees(g),mu),'all-time',min(best) if best else None,flush=True)
        print('   least gap (deg) by rays:',' '.join('%d:%.3f'%(k,np.degrees(gm[k])) for k in sorted(gm) if k<36),flush=True); pickle.dump(gR,open('gap_'+fn,'wb'))
        pickle.dump({k:best[k] for k in sorted(best)[:3]},open(fn,'wb'))
