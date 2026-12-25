# G(type): numerical sup of P(every ray of a base has a neighbour outside the base closer to the arrow).
# ray type (s,e): s=1 if the ray lies in a second base (two orthogonal neighbours), e further neighbours at free angles.
import numpy as np, itertools, json, sys
from multiprocessing import Pool
N=16000; i=np.arange(N)+.5; z=1-2*i/N; p=np.pi*(1+5**.5)*i; r=np.sqrt(1-z*z); u=np.stack([r*np.cos(p),r*np.sin(p),z],1); u=u[np.abs(u).max(1)<2**-.5]
need=[np.abs(u[:,k])/np.sqrt(1-u[:,k]**2) for k in range(3)]; phi=[np.arctan2(u[:,(k+2)%3],u[:,(k+1)%3]) for k in range(3)]
A=np.pi*np.arange(90)/90
S=[np.abs(np.cos(phi[k][:,None]-A[None]))>need[k][:,None] for k in range(3)]   # neighbour of ray k at angle A blocks
P=[s|np.roll(s,-45,1) for s in S]                                              # an orthogonal pair of neighbours
TY=[(s,e) for s in (0,1) for e in range(0,5) if s or e]
def one(t):
    R=np.random.default_rng(hash(t)%2**31); best=0
    slots=[(k,'P') for k in range(3) if t[k][0]]+[(k,'S') for k in range(3) for _ in range(t[k][1])]
    for _ in range(8):
        a=[int(R.integers(90)) for _ in slots]; cur=-1
        while 1:
            for q in R.permutation(len(slots)):
                k=slots[q][0]; oth=np.ones(len(u),bool)
                for kk in range(3):
                    if kk!=k: oth&=np.any([ (P if c=='P' else S)[kk][:,a[j]] for j,(x,c) in enumerate(slots) if x==kk],axis=0)
                same=np.zeros(len(u),bool)
                for j,(x,c) in enumerate(slots):
                    if x==k and j!=q: same|=(P if c=='P' else S)[k][:,a[j]]
                M=(P if slots[q][1]=='P' else S)[k]; v=((M|same[:,None])&oth[:,None]).sum(0); a[q]=int(v.argmax()); new=v.max()
            if new<=cur: break
            cur=new
        best=max(best,cur/N)
    return t,float(best)
if __name__=='__main__':
    L=list(itertools.combinations_with_replacement(TY,3)); 
    with Pool(12) as p: G=dict(p.imap_unordered(one,L))
    json.dump([[k,v] for k,v in G.items()],open('G.json','w'))
    print('all blocked',len(u)/N)
    for t in [((1,0),)*3,((0,1),(1,0),(1,0)),((0,1),)*3,((1,1),)*3,((1,2),)*3,((1,4),)*3,((0,4),)*3]: print(t,round(G[tuple(sorted(t))],4))
    # greatest sum over the bases for a flat system: n rays, T bases, E' further pairs
    ex={24:59,26:67,28:76,30:85}
    for n in ex:
        for T in range(11,2*n//3+1):
            sh=3*T-n; si=2*n-3*T
            if sh<0: continue
            def ub(E):   # Lagrangian bound: prices for shared incidences (2 sh in all) and for extra incidences
                b=9
                for lam in np.linspace(0,.05,26):
                    for mu in np.linspace(-.05,.05,41):
                        b=min(b,max(T*max(g-lam*sum(x[1]/(1+x[0]) for x in t)-mu*sum(x[0] for x in t) for t,g in G.items())+lam*2*E+mu*2*sh,0))
                return b
            Em=ex[n]-3*T; need=None; lo,hi=0,Em
            if ub(0)<1:
                while hi-lo>1:
                    m=(lo+hi)//2
                    if ub(m)<1: lo=m
                    else: hi=m
                need=hi if ub(lo)<1 else lo
            print('n',n,'T',T,'E\' at most',Em,'| sum of G at E\'=0: %.2f, at max: %.2f'%(ub(0),ub(Em)),'| E\' needed >=',need,flush=True)
