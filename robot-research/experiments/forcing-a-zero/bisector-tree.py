# own check: tree in which every ray has two blockers at 45 degrees between its mates; greedy failure of the central base by depth
import numpy as np
s=2**-.5; R=[np.array(x,float) for x in ((1,0,0),(0,1,0),(0,0,1))]; bases=[]; par=[]
key={} ; rays=[]; adj=[]
def add(v):
    rays.append(v); adj.append(set()); return len(rays)-1
def base(a,b,c):
    for x,y in ((a,b),(a,c),(b,c)): adj[x].add(y); adj[y].add(x)
def grow(t,skip,d):
    # t: three ray numbers (a base); every ray but `skip` gets its two blockers w, each with a base {w, mates}
    if d==0: return
    for i in range(3):
        a=t[i]; p,q=rays[t[(i+1)%3]],rays[t[(i+2)%3]]; have=skip.get(a,[])
        for sg in (1,-1):
            w=(p+sg*q)*s
            if any(abs(abs(w@h)-1)<1e-9 for h in have): continue
            k=add(w); adj[k].add(a); adj[a].add(k)
            # base through w in which a is one of the two blockers of w: mates m1,m2 with a=(m1+-m2)/sqrt2
            o=np.cross(w,rays[a]); m1,m2=(rays[a]+o)*s,(rays[a]-o)*s; x,y=add(m1),add(m2); base(k,x,y); grow((k,x,y),{k:[rays[a]]},d-1)
r=np.random.default_rng(2); u=r.normal(size=(60000,3)); u/=np.linalg.norm(u,axis=1)[:,None]
for d in (1,2,3):
    rays.clear(); adj.clear(); t=tuple(add(v) for v in R); base(*t); grow(t,{},d)
    S=(u@np.array(rays).T)**2; n=len(rays); memo={}
    def one(v,U,depth=0): # chosen iff no larger neighbour chosen
        res=np.ones(len(U),bool)
        if v in memo: return memo[v]
        for w in adj[v]:
            big=S[:,w]>S[:,v]
            if big.any(): res&=~(big&one(w,U))
        return res
    # process per direction by order (vectorised)
    o=np.argsort(-S,axis=1); on=np.zeros(S.shape,bool); bl=on.copy(); M=np.zeros((n,n),bool)
    for v in range(n):
        for w in adj[v]: M[v,w]=True
    ix=np.arange(len(u))
    for k in range(n): v=o[:,k]; ok=~bl[ix,v]; on[ix,v]=ok; bl|=M[v]&ok[:,None]
    f=~on[:,:3].any(1); print('depth',d,'rays',n,'central base left without a 1: %.4f +- %.4f'%(f.mean(),(f.mean()*(1-f.mean())/len(u))**.5),flush=True)
