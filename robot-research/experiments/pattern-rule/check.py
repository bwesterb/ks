# CHECKER of a certificate (no code shared with gen.py / lp2.py).   usage: check.py certificate.json
# Accepts only if   (1) the file describes the graph correctly,  (2) condition (*) holds exactly for every set without a right angle,
# (3) for every term and every box of angles the bound is <= z of the term,  (4) the sum of all z is < 1.   See PROOF.md, sections 2 to 4.
import sys,json,math
import numpy as np
C=json.load(open(sys.argv[1])); fail=lambda m: (print('REJECTED:',m),sys.exit(1))
# ---------- (1) the graph ----------
s=C['graph']; n=ord(s[0])-63; bits=[]
for ch in s[1:]:
    v=ord(ch)-63
    for k in (32,16,8,4,2,1): bits.append(1 if v&k else 0)
nbr=[0]*n; p=0
for j in range(1,n):
    for i in range(j):
        if bits[p]: nbr[i]|=1<<j; nbr[j]|=1<<i
        p+=1
tri=set()
for a in range(n):
    for b in range(a+1,n):
        if nbr[a]>>b&1:
            for c in range(b+1,n):
                if nbr[a]>>c&1 and nbr[b]>>c&1: tri.add((a,b,c))
bases=[tuple(b) for b in C['bases']]
if set(tuple(sorted(b)) for b in bases)!=tri or len(bases)!=len(tri): fail('list of bases')
q=C['q']; SC=C['scale']; NB=C['NB']; Nz=C['Nz']; Nphi=C['Nphi']; sub=C['sub']
if not all(isinstance(v,int) and v>0 for v in (q,SC,NB,Nz,Nphi,sub)) or Nphi%4: fail('parameters')
terms=[]
for t in C['terms']:
    b=bases[t['base']]; (ax1,v1),(ax2,v2)=t['groups']; ok=True
    for ax,vs in ((ax1,v1),(ax2,v2)):
        ray=b[ax]
        ok&=len(vs) in (1,2) and all((nbr[ray]>>v&1) and v not in b for v in vs)
        if len(vs)==2: ok&=bool(nbr[vs[0]]>>vs[1]&1)          # two neighbours of one ray that are orthogonal: 90 degrees apart
    vs=v1+v2; ok&=len(set(vs))==len(vs) and len(t['psi'])==1<<len(vs) and all(isinstance(x,int) and x>=0 for x in t['psi']) and isinstance(t['z'],int) and t['z']>=0
    if not ok: fail('term %s'%t['groups'])
    terms.append((t['base'],ax1,len(v1),ax2,len(v2),[1<<v for v in vs],t['psi'],t['z']))
# ---------- (2) condition (*), exactly, all sets without a right angle ----------
bmask=[sum(1<<x for x in b) for b in bases]; byb=[[tm for tm in terms if tm[0]==i] for i in range(len(bases))]
least=None; count=0; stack=[(0,0,0)]
while stack:
    v,D,dead=stack.pop()
    if v==n:
        count+=1; tot=0
        for i,bm in enumerate(bmask):
            if bm&D: continue
            for tm in byb[i]:
                y=0
                for k,m in enumerate(tm[5]):
                    if m&D: y|=1<<k
                tot+=tm[6][y]
        if least is None or tot<least: least=tot
        continue
    stack.append((v+1,D,dead))
    if not dead>>v&1: stack.append((v+1,D|1<<v,dead|nbr[v]))
print('(*) sets without a right angle: %d, least left side %d/%d'%(count,least,q))
if least<q: fail('condition (*)')
# ---------- (3) bounds for the integrals ----------
ZTOP=0.70711; dz=ZTOP/Nz; area=[]; cen=[]
for j in range(Nz):
    acc=np.zeros(Nphi//4)
    for u in range(sub):
        ztop=(j+(u+1)/sub)*dz; x=1-2*ztop*ztop-1e-12
        beta=math.atan(math.sqrt(x))/(2*math.pi)*(1-1e-9) if x>0 else 0.0        # lower bound of beta(ztop) in turns
        k=np.arange(Nphi//4); ov=np.minimum((k+1)/Nphi,0.25-beta)-np.maximum(k/Nphi,beta)
        acc+=np.where(ov>-1e-13,ov+2e-13,0.0)*(dz/sub)
    for quad in range(4):
        for k in np.nonzero(acc>0)[0]:
            area.append(math.ceil(acc[k]*(1+1e-9)*SC)); zc=(j+.5)*dz; ph=2*math.pi*(quad*(Nphi//4)+k+.5)/Nphi; r=math.sqrt(1-zc*zc)
            cen.append((r*math.cos(ph),r*math.sin(ph),zc))
area=np.array(area,dtype=np.float64); cen=np.array(cen); nc=len(area)
rho=0.72*dz+math.pi/Nphi+1e-9; w=math.pi/2/NB; eps=rho+w/2+1e-9
if eps>=math.pi/4: fail('division too coarse')
print('cells %d, sum of the areas %.6f (gap 0.121320), radius %.5f, boxes of %.5f rad'%(nc,area.sum()/SC,rho,w))
status={}
def stat(ax,size):
    """status[i][o] for the box i of the angle and the neighbour o: 0 surely outside the cap, 1 surely inside, 2 undecided; all cells"""
    if (ax,size) not in status:
        S=np.zeros((2*NB,size,nc),dtype=np.int8); u=cen[:,(ax+1)%3]; v=cen[:,(ax+2)%3]
        for i in range(2*NB):
            for o in range(size):
                a=(i+.5)*w+o*math.pi/2; ang=np.arccos(np.minimum(1.0,np.abs(u*math.cos(a)+v*math.sin(a))))
                S[i,o]=np.where(ang<math.pi/4-eps-1e-9,1,np.where(ang>math.pi/4+eps+1e-9,0,2))
        status[ax,size]=S
    return status[ax,size]
def onehot(ax,size):
    """for each combination of statuses of the neighbours of one angle: 0/1 matrix [box, cell]"""
    S=stat(ax,size); out={}
    if size==1:
        for a in range(3): out[(a,)]=(S[:,0]==a).astype(np.float64)
    else:
        for a in range(3):
            for b in range(3): out[(a,b)]=((S[:,0]==a)&(S[:,1]==b)).astype(np.float64)
    return out
def allowed(st):
    r=[0]
    for o,a in enumerate(st): r=[y|(b<<o) for y in r for b in ((0,1) if a==2 else (a,))]
    return r
bytype={}
for tm in terms: bytype.setdefault(tm[1:5],[]).append(tm)
total=0; nbox=0; worst=0
for (ax1,z1,ax2,z2),lst in sorted(bytype.items()):
    r2=NB if ax1!=ax2 else 2*NB; O1=onehot(ax1,z1); O2=onehot(ax2,z2)
    bound=[np.zeros((NB,r2)) for _ in lst]
    if area.sum()*max(max(tm[6]) for tm in lst)>=2**52: fail('numbers too large for exact floating point')
    for c1,m1 in O1.items():
        left=m1[:NB]*area                                   # [box of angle 1, cell], integers
        for c2,m2 in O2.items():
            h=left@m2[:r2].T                                  # area of the cells with statuses (c1,c2), for every box; integers < 2^53, exact
            for b,tm in zip(bound,lst):
                mx=max(tm[6][y1|(y2<<z1)] for y1 in allowed(c1) for y2 in allowed(c2))
                if mx: b+=h*mx
    for b,tm in zip(bound,lst):
        top=int(b.max()); nbox+=b.size; total+=tm[7]
        if top>tm[7]: fail('bound %d above z = %d in term %s of base %d'%(top,tm[7],C['terms'][terms.index(tm)]['groups'],tm[0]))
        if tm[7]: worst=max(worst,top/tm[7])
print('terms %d, boxes checked %d, largest bound/z %.9f'%(len(terms),nbox,worst))
# ---------- (4) ----------
print('sum of z = %d / %d = %.6f'%(total,SC*q,total/(SC*q)))
if total>=SC*q: fail('sum of the bounds is not below 1')
print('ACCEPTED: no KS system has this graph (given Theorem P and sections 2 to 4 of PROOF.md)')
