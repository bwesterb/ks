# GENERATOR of certificates.  usage: gen.py file.g6 index out.json NB Nz Nphi sub q [rounds]        (certificate for a graph)
#                                    gen.py sys:ck31 0 - NB Nz Nphi sub q [rounds]                  (CONTROL: a real system, only the boxes that
#                                                                                                    contain its true angles; the value must be >= 1)
# phi(t,Y) = sum over pairs r of free angles of t of psi_r(Y and S_r).  LP minimises the certified bound for a uniform division of the angles.
import sys,json,math,time,itertools,os
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,vstack
from lp2 import g6,structure,indep
Z=0.70711; SC=2**40
class Cells:
    def __init__(s,NB,Nz,Nphi,sub):
        s.NB=NB; dz=Z/Nz; zs=(np.arange(Nz*sub)+1)*dz/sub
        x=1-2*zs*zs-1e-12; b=np.where(x>0,np.arctan(np.sqrt(np.maximum(x,0))),0)/(2*math.pi)*(1-1e-9)
        k=np.arange(Nphi//4); lo=k/Nphi; hi=(k+1)/Nphi
        ov=np.minimum(hi[None,:],.25-b[:,None])-np.maximum(lo[None,:],b[:,None])+1e-13; ov=np.where(ov>1e-13*.5,ov,0)
        A=np.tile((ov*(dz/sub)).reshape(Nz,sub,-1).sum(1),(1,4)); jz,kp=np.nonzero(A>0)
        s.A=np.ceil(A[jz,kp]*(1+1e-9)*SC); zc=(jz+.5)*dz; pc=(kp+.5)/Nphi*2*math.pi; r=np.sqrt(1-zc*zc)
        s.P=np.stack([r*np.cos(pc),r*np.sin(pc),zc],1); s.rho=.72*dz+.5*2*math.pi/Nphi+1e-9; s.w=math.pi/2/NB
        e=s.rho+s.w/2+1e-9; s.tin=math.cos(math.pi/4-e)+1e-12; s.tout=math.cos(math.pi/4+e)-1e-12; s.cc={}; s.hc={}
    def code1(s,ax,size,i):
        out=np.zeros(len(s.A),np.int64)
        for o in range(size):
            a=(i+.5)*s.w+o*math.pi/2; d=np.abs(s.P[:,(ax+1)%3]*math.cos(a)+s.P[:,(ax+2)%3]*math.sin(a))
            out+=np.where(d>s.tin,1,np.where(d<s.tout,0,2))*3**o
        return out
    def codes(s,ax,size):
        if (ax,size) not in s.cc: s.cc[ax,size]=np.array([s.code1(ax,size,i) for i in range(2*s.NB)])
        return s.cc[ax,size]
    def H(s,a1,z1,a2,z2):
        key=(a1,z1,a2,z2)
        if key in s.hc: return s.hc[key]
        c1=s.codes(a1,z1); c2=s.codes(a2,z2); n1,n2=3**z1,3**z2; r2=s.NB if a1!=a2 else 2*s.NB
        H=np.zeros((s.NB*r2,n1*n2))
        for i1 in range(s.NB):
            base=c1[i1]*n2
            for i2 in range(r2): H[i1*r2+i2]=np.bincount(base+c2[i2],weights=s.A,minlength=n1*n2)
        s.hc[key]=H; return H
    def Hbox(s,a1,z1,i1,a2,z2,i2):
        n1,n2=3**z1,3**z2; return np.bincount(s.code1(a1,z1,i1)*n2+s.code1(a2,z2,i2),weights=s.A,minlength=n1*n2)[None,:]
def sets(code,size):
    """sub-patterns allowed by a status code (0 out, 1 in, 2 undecided per neighbour, base 3)"""
    opts=[]
    for o in range(size):
        st=code//3**o%3; opts.append([0,1] if st==2 else [st])
    return [sum(b<<o for o,b in enumerate(c)) for c in itertools.product(*opts)]
def loadsys(name):
    L=[l for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../local-minimality/'+name+'.txt')).read().split('\n') if l.strip()]; d=math.sqrt(int(L[0]))
    R=np.array([[a[0]+a[1]*d,a[2]+a[3]*d,a[4]+a[5]*d] for a in (list(map(int,l.split())) for l in L[1:])],float); R/=np.linalg.norm(R,axis=1)[:,None]
    G=np.abs(R@R.T)<1e-9; n=len(R); return n,[(i,j) for j in range(n) for i in range(j) if G[i,j]],R
if __name__=='__main__':
    f,idx,outf=sys.argv[1],int(sys.argv[2]),sys.argv[3]; NB,Nz,Nphi,sub,q=[int(x) for x in sys.argv[4:9]]; rounds=int(sys.argv[9]) if len(sys.argv)>9 else 25
    t0=time.time(); true=f.startswith('sys:')
    if true: n,E,R=loadsys(f[4:]); line=f
    else: line=[x for x in open(f) if x.strip()][idx].split()[0]; n,E=g6(line)
    adj,T,groups_of,terms=structure(n,E,2)
    cells=Cells(NB,Nz,Nphi,sub); print(f,idx,'cells',len(cells.A),'area of all cells %.6f (gap %.6f)'%(cells.A.sum()/SC,3/math.sqrt(2)-2),'rho %.5f w %.5f'%(cells.rho,cells.w),flush=True)
    off=[];moff=[];zoff=[];nv=0; HH=[]
    for it in terms:
        z1,z2=it['sizes']; a1,a2=it['axes']; it['n1'],it['n2']=3**z1,3**z2
        off.append(nv); nv+=1<<(z1+z2); moff.append(nv); nv+=it['n1']*it['n2']; zoff.append(nv); nv+=1
        if not true: HH.append(cells.H(a1,z1,a2,z2))
        else:
            t=T[it['base']]; g=groups_of[it['base']]; ang=[]
            for j in it['groups']:
                ax,vs=g[j]; a=[math.atan2(R[v]@R[t[(ax+2)%3]],R[v]@R[t[(ax+1)%3]])%math.pi for v in vs]
                assert abs(R[vs[0]]@R[t[ax]])<1e-9 and (len(vs)==1 or abs((a[1]-a[0])%math.pi-math.pi/2)<1e-9); ang.append(a[0])
            if a1!=a2: ang=[min(a,math.pi-a) for a in ang]
            elif ang[0]>=math.pi/2: ang=[ang[0]-math.pi/2,(ang[1]-math.pi/2)%math.pi]
            i1,i2=[min(2*NB-1,int(a/cells.w)) for a in ang]; assert i1<=NB; i1=min(i1,NB-1); HH.append(cells.Hbox(a1,z1,i1,a2,z2,i2))
    print('tables %.0fs'%(time.time()-t0),flush=True)
    # (*) : one row per set D, stored as the pattern D leaves on the neighbours of each base it misses
    Ds=indep(n,adj); tm=[sum(1<<x for x in t) for t in T]; nbm=[sum(1<<v for ax,vs in g for v in vs) for g in groups_of]
    keyid=[{} for _ in T]; rows=set()
    for D in Ds:
        r=tuple(-1 if tm[b]&D else keyid[b].setdefault(D&nbm[b],len(keyid[b])) for b in range(len(T)))
        if max(r)<0: raise SystemExit('the graph has a colouring: no phi exists')
        rows.add(r)
    K=np.array(sorted(rows)); tb=[[ii for ii,it in enumerate(terms) if it['base']==b] for b in range(len(T))]
    keys=[sorted(kd,key=kd.get) for kd in keyid]
    VI=[[ [off[ii]+sum(1<<i for i,v in enumerate(terms[ii]['verts']) if key>>v&1) for ii in tb[b]] for key in keys[b]] for b in range(len(T))]
    VA=[np.array(v) for v in VI]
    print('rays',n,'bases',len(T),'terms',len(terms),'independent sets',len(Ds),'different rows',len(K),'variables',nv,'%.0fs'%(time.time()-t0),flush=True)
    def lhs(x): 
        tot=np.zeros(len(K))
        for b in range(len(T)): val=np.concatenate([x[VA[b]].sum(1),[0.]]); tot+=val[K[:,b]]
        return tot
    mr=[];mc=[];mv=[];k=0
    for ii,it in enumerate(terms):
        z1,z2=it['sizes']
        for c1 in range(it['n1']):
            for c2 in range(it['n2']):
                for y1 in sets(c1,z1):
                    for y2 in sets(c2,z2): mr+=[k,k]; mc+=[off[ii]+y1+(y2<<z1),moff[ii]+c1*it['n2']+c2]; mv+=[1,-1]; k+=1
    Am=coo_matrix((mv,(mr,mc)),shape=(k,nv)).tocsr(); nm=k
    active=[set(range(0,len(HH[ii]),max(1,len(HH[ii])//25))) for ii in range(len(terms))]
    rs=np.random.default_rng(1); act=set(rs.choice(len(K),min(len(K),1500),replace=False).tolist())
    c=np.zeros(nv); c[zoff]=1; bounds=[(0,2)]*nv
    for rnd in range(rounds):
        gr=[];gc=[];gv=[];k=0
        for ii,it in enumerate(terms):
            m=it['n1']*it['n2']
            for b in sorted(active[ii]):
                gr+=[k]*(m+1); gc+=list(range(moff[ii],moff[ii]+m))+[zoff[ii]]; gv+=list(HH[ii][b]/SC)+[-1]; k+=1
        Ag=coo_matrix((gv,(gr,gc)),shape=(k,nv)).tocsr()
        sr=[];sc=[]
        for j,r in enumerate(sorted(act)):
            for b in range(len(T)):
                if K[r,b]>=0: v=VI[b][K[r,b]]; sr+=[j]*len(v); sc+=v
        Astar=coo_matrix((-np.ones(len(sr)),(sr,sc)),shape=(len(act),nv)).tocsr()   # repeated (row, column) add up
        res=linprog(c,A_ub=vstack([Astar,Am,Ag]),b_ub=np.concatenate([-np.ones(len(act)),np.zeros(nm+k)]),bounds=bounds,method='highs')
        x=res.x; worst=0; tot=0
        for ii,it in enumerate(terms):
            val=HH[ii]@x[moff[ii]:moff[ii]+it['n1']*it['n2']]/SC; tot+=val.max(); v=val-x[zoff[ii]]; worst=max(worst,v.max())
            active[ii].update(j for j in np.argsort(-v)[:30] if v[j]>1e-7)
        L=lhs(x); bad=np.nonzero(L<1-1e-7)[0]; bad=bad[np.argsort(L[bad])][:2500]; act.update(bad.tolist())
        print('round',rnd,'LP %.5f'%x[zoff].sum(),'bound of this phi %.5f'%tot,'worst box violation %.5f'%worst,'least (*) %.4f'%L.min(),'rows',len(act),k,'%.0fs'%(time.time()-t0),flush=True)
        if worst<3e-5 and not len(bad): break
    else: raise SystemExit('not converged')
    if true: print('CONTROL %s: value with the true angles only %.5f (must be >= 1)'%(f,x[zoff].sum())); sys.exit()
    # rounding to fractions with denominator q, exact check of (*), exact bounds
    out=dict(graph=line,source=[os.path.basename(f),idx],NB=NB,Nz=Nz,Nphi=Nphi,sub=sub,q=q,scale=SC,bases=[list(t) for t in T],terms=[])
    xi=np.zeros(nv,dtype=np.int64)
    for ii,it in enumerate(terms):
        for j in range(off[ii],moff[ii]): xi[j]=int(math.ceil(x[j]*q-1e-5)) if x[j]>1e-9 else 0
    least=int(lhs(xi).min()); print('least left side of (*) after rounding: %d/%d'%(least,q)); assert least>=q
    tot=0
    for ii,it in enumerate(terms):
        z1,z2=it['sizes']; M=np.zeros(it['n1']*it['n2']); ps=[int(v) for v in xi[off[ii]:moff[ii]]]
        for c1 in range(it['n1']):
            for c2 in range(it['n2']): M[c1*it['n2']+c2]=max(ps[y1+(y2<<z1)] for y1 in sets(c1,z1) for y2 in sets(c2,z2))
        b=HH[ii]@M; zz=int(b.max()); zz=zz+zz//10**7+1 if zz else 0; tot+=zz
        g=groups_of[it['base']]
        if zz: out['terms'].append(dict(base=it['base'],groups=[[g[j][0],g[j][1]] for j in it['groups']],psi=ps,z=zz,worst_box=int(b.argmax())))
    out['sum_z']=tot; out['value']=tot/(SC*q); json.dump(out,open(outf,'w'))
    print('CERTIFIED sum (generator): %.5f'%(tot/(SC*q)),'terms with psi not 0:',len(out['terms']),'written',outf,'%.0fs'%(time.time()-t0))
