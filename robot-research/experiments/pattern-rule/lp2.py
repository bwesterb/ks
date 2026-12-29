# generator, part 1: phi(t,Y) = sum over terms r of psi_r(Y and S_r), S_r = the neighbours belonging to at most kmax free angles of the base t.
# usage: lp2.py file.g6 index out.json kmax step [lambda]
import sys,json,math,time,itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,vstack
def g6(s):
    d=[ord(c)-63 for c in s.strip()]; n=d[0]; b=[(x>>k)&1 for x in d[1:] for k in range(5,-1,-1)]
    return n,[p for p,q in zip([(i,j) for j in range(n) for i in range(j)],b) if q]
def structure(n,E,kmax):
    adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    T=sorted((a,b,c) for a,b in E for c in range(b+1,n) if c in adj[a] and c in adj[b])
    terms=[]; groups_of=[]
    for ti,t in enumerate(T):
        groups=[]   # (axis, [vertices])  second vertex is at +90 degrees
        for ax,a in enumerate(t):
            nb=sorted(adj[a]-set(t)); used=set()
            for v in nb:
                if v in used: continue
                p=[u for u in nb if u in adj[v]]; assert len(p)<=1
                groups.append((ax,[v]+p)); used.update([v]+p)
        groups_of.append(groups)
        for r in itertools.combinations(range(len(groups)),min(kmax,len(groups))):
            terms.append(dict(base=ti,groups=list(r),axes=[groups[i][0] for i in r],sizes=[len(groups[i][1]) for i in r],verts=[v for i in r for v in groups[i][1]]))
    return adj,T,groups_of,terms
def indep(n,adj):
    out=[]; am=[sum(1<<j for j in adj[i]) for i in range(n)]
    def go(i,D,dead):
        if i==n: out.append(D); return
        go(i+1,D,dead)
        if not dead>>i&1: go(i+1,D|1<<i,dead|am[i])
    go(0,0,0); return out
class Geo:
    def __init__(s,step,npts=300000):
        s.step=step; s.na=round(180/step); i=np.arange(npts)+.5; z=1-2*i/npts; ph=i*math.pi*(3-math.sqrt(5)); r=np.sqrt(1-z*z)
        P=np.stack([r*np.cos(ph),r*np.sin(ph),z],1); P=P[(P*P).max(1)<.5]; s.P=P; s.w=(3/math.sqrt(2)-2)/len(P); s.cache={}; s.inc={}
        for ax in range(3):
            x,y=P[:,(ax+1)%3],P[:,(ax+2)%3]
            for j in range(s.na):
                a=math.radians(j*step); s.inc[ax,j]=((x*math.cos(a)+y*math.sin(a))**2>.5).astype(np.int64)
    def table(s,axes,sizes):
        key=(tuple(axes),tuple(sizes))
        if key in s.cache: return s.cache[key]
        C=list(itertools.product(range(s.na),repeat=len(axes))); nb=sum(sizes); A=np.zeros((len(C),1<<nb))
        for ci,c in enumerate(C):
            code=0; b=0
            for ax,sz,j in zip(axes,sizes,c):
                for o in range(sz): code=code+(s.inc[ax,(j+o*(s.na//2))%s.na]<<b); b+=1
            A[ci]=np.bincount(code,minlength=1<<nb)*s.w
        s.cache[key]=(C,A); return C,A
if __name__=='__main__':
    f,idx,outf,kmax,step=sys.argv[1],int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),float(sys.argv[5]); lam=float(sys.argv[6]) if len(sys.argv)>6 else 0
    t0=time.time(); line=[x for x in open(f) if x.strip()][idx].strip(); n,E=g6(line); adj,T,groups_of,terms=structure(n,E,kmax)
    off=[]; nv=0
    for it in terms: off.append(nv); nv+=1<<len(it['verts'])
    npsi=nv; zoff=nv; nv+=len(terms)
    Ds=indep(n,adj); rows=set(); tm=[sum(1<<x for x in t) for t in T]
    for D in Ds:
        r=[]
        for ii,it in enumerate(terms):
            if not tm[it['base']]&D: r.append(off[ii]+sum(1<<i for i,v in enumerate(it['verts']) if D>>v&1))
        if not r: raise SystemExit('the graph has a colouring: no phi exists')
        rows.add(tuple(r))
    rows=sorted(rows); print('rays',n,'bases',len(T),'terms',len(terms),'independent sets',len(Ds),'different rows',len(rows),'variables',nv,'%.0fs'%(time.time()-t0),flush=True)
    ri=np.repeat(np.arange(len(rows)),[len(r) for r in rows]); ci=np.concatenate([np.array(r) for r in rows])
    Astar=coo_matrix((-np.ones(len(ri)),(ri,ci)),shape=(len(rows),nv)).tocsr(); bstar=-np.ones(len(rows))
    geo=Geo(step); tabs=[geo.table(it['axes'],it['sizes']) for it in terms]; print('tables %.0fs'%(time.time()-t0),flush=True)
    active=[set(range(0,len(tabs[ii][0]),max(1,len(tabs[ii][0])//30))) for ii in range(len(terms))]
    c=np.zeros(nv); c[zoff:]=1; c[:npsi]=lam
    bounds=[(0,2)]*npsi+[(0,None)]*len(terms)
    for rnd in range(40):
        gr=[];gc=[];gv=[];k=0
        for ii,it in enumerate(terms):
            C,A=tabs[ii]; m=1<<len(it['verts'])
            for ci_ in sorted(active[ii]):
                gr+=[k]*(m+1); gc+=list(range(off[ii],off[ii]+m))+[zoff+ii]; gv+=list(A[ci_])+[-1]; k+=1
        Ag=coo_matrix((gv,(gr,gc)),shape=(k,nv)).tocsr()
        res=linprog(c,A_ub=vstack([Astar,Ag]),b_ub=np.concatenate([bstar,np.zeros(k)]),bounds=bounds,method='highs')
        x=res.x; worst=0; tot=0; added=0
        for ii,it in enumerate(terms):
            C,A=tabs[ii]; val=A@x[off[ii]:off[ii]+(1<<len(it['verts']))]; tot+=val.max(); v=val-x[zoff+ii]; worst=max(worst,v.max())
            new=[j for j in np.argsort(-v)[:40] if v[j]>1e-7 and j not in active[ii]]; active[ii].update(new); added+=len(new)
        print('round',rnd,'LP %.5f'%x[zoff:].sum(),'sum of grid maxima %.5f'%tot,'worst violation %.5f'%worst,'rows',k,'%.0fs'%(time.time()-t0),flush=True)
        if worst<2e-5: break
    out=dict(graph=line,file=f,index=idx,kmax=kmax,step=step,lp=float(tot),T=[list(t) for t in T],terms=[])
    for ii,it in enumerate(terms):
        C,A=tabs[ii]; p=x[off[ii]:off[ii]+(1<<len(it['verts']))]; val=A@p; j=int(val.argmax())
        out['terms'].append(dict(base=it['base'],axes=it['axes'],sizes=it['sizes'],verts=it['verts'],psi=[float(v) for v in p],z=float(val.max()),arg=[c_*step for c_ in C[j]]))
    json.dump(out,open(outf,'w')); print('written',outf)
