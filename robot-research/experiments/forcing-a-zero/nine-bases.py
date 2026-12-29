# do the nine bases of nine-bases.txt cover the cap of 45 degrees round v = (0,0,1), and can v be 1?
import numpy as np,itertools
B=np.loadtxt('nine-bases.txt').reshape(9,3,3)
print('orthonormal to',max(abs(b@b.T-np.eye(3)).max() for b in B))
r=np.random.default_rng(11); v=np.array([0,0,1.])
def cap(N): z=r.uniform(np.sqrt(.5),1,N); p=r.uniform(0,2*np.pi,N); s=np.sqrt(1-z*z); return np.stack([s*np.cos(p),s*np.sin(p),z],1)
D=lambda u,b:((u@b.T)**2).max(1)
bad=0; worst=0
for _ in range(20):
    u=cap(500000); m=np.min([D(u,b) for b in B],0); bad+=(m>.5+1e-9).sum(); worst=max(worst,m.max())
# climb from the worst points
u=cap(300000); m=np.min([D(u,b) for b in B],0); u=u[np.argsort(-m)[:3000]]; s=.02
for _ in range(400):
    w=u+r.normal(size=u.shape)*s*r.random((len(u),1)); w/=np.linalg.norm(w,axis=1)[:,None]; f=lambda x:np.where(x[:,2]>=np.sqrt(.5),np.min([D(x,b) for b in B],0),0); g=f(w)>f(u); u[g]=w[g]; s*=.98
print('10 million random points: uncovered',bad,'largest value',worst,'| after climbing',np.min([D(u,b) for b in B],0).max(),'(covered means <= 0.5)')
for k in range(9): u=cap(400000); print(k,'left out: uncovered %.1f%%'%(100*(np.min([D(u,b) for i,b in enumerate(B) if i!=k],0)>.5).mean()),end='; ')
R=[]; 
for x in [v]+[x for b in B for x in b]:
    if not any(abs(abs(x@y)-1)<1e-9 for y in R): R.append(x)
R=np.array(R); G=abs(R@R.T)<1e-9; T=[t for t in itertools.combinations(range(len(R)),3) if all(G[a,b] for a,b in itertools.combinations(t,2))]
tot=[0,0]
def go(i,ones):
    if i==len(T): 
        S=frozenset(ones); seen.add(S); return
    h=[x for x in T[i] if x in ones]
    if h: return go(i+1,ones)
    for x in T[i]:
        if not any(G[x,y] for y in ones): go(i+1,ones|{x})
for a in (0,1):
    seen=set(); go(0,frozenset([0]) if a else frozenset())
    if a: print('colourings of the bases with v = 1:',len(seen))
    else: print('\nrays',len(R),'bases',len(T),'right angles',G.sum()//2,'colourings',len(seen))
