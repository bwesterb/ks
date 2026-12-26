"""Certificate: 17 bases on 28 rays cover the sphere (45-degree rule).
 a = 0.754877..., root of a^3+a^2=1.  25 rays with coordinates in Z[a] (exact arithmetic), and one base M defined by
 three orthogonality conditions (existence: Newton-Kantorovich / interval step in mpmath intervals).
 Lemma. f(u)=min_b max_{v in b} <u,v>^2 has a maximum at some u. If f(u)>1/2: with active rays (one per active base, its strict largest,
 since two rays of a base cannot both exceed 1/2) u is the point where the x-values of 1, 2 or 3 signed rays are equal and
 u is in their positive hull (stationarity).  One ray: u=v, c=1.  Such a set has no orthogonal pair (else c<=1/2, as x_v+x_w<=1).
 So: for every ray, every non-orthogonal pair, every triple without orthogonal pair, all signs: either u not in the positive hull,
 or c<1/2, or some base has max < c.  All inequalities are checked in interval arithmetic."""
import itertools, sys
import mpmath as mp
from mpmath import iv
iv.dps=40; mp.mp.dps=60
# exact field: polynomials (p,q,r) = p+q a+r a^2, a^3 = 1-a^2
def mul(x,y):
    c=[0]*5
    for i in range(3):
        for j in range(3): c[i+j]+=x[i]*y[j]
    for k in (4,3): c[k-3]+=c[k]; c[k-1]-=c[k]; c[k]=0
    return tuple(c[:3])
def add(x,y): return tuple(p+q for p,q in zip(x,y))
def neg(x): return tuple(-p for p in x)
def dot(v,w):
    s=(0,0,0)
    for x,y in zip(v,w): s=add(s,mul(x,y))
    return s
def cross(v,w):
    f=lambda i,j: add(mul(v[i],w[j]),neg(mul(v[j],w[i]))); return (f(1,2),f(2,0),f(0,1))
O,I,A,A2=(0,0,0),(1,0,0),(0,1,0),(0,0,1); A3=(1,0,-1); n=neg
lab=[[0,1,2],[3,4,5],[6,7,8],[6,9,10],[9,1,11],[12,9,13],[14,15,16],[16,0,17],[15,11,18],[13,19,20],[21,22,10],[22,4,17],[2,19,21],[23,16,12],[17,7,24],[6,14,3],[25,26,27]]
X={0:(A3,I,A),1:(I,O,n(A2)),2:(A2,n(I),I),3:(O,I,n(A2)),4:(I,A2,I),5:(I,n(A3),n(A)),6:(I,O,O),7:(O,I,A3),8:(O,n(A3),I),9:(O,I,O),10:(O,O,I),
 11:(A2,O,I),12:(n(A3),O,I),13:(I,O,A3),14:(O,A2,I),15:(I,I,n(A2)),16:(I,n(A),A3),17:(n(A),n(A3),I),18:(n(A),I,A3),19:(n(A3),A,I),21:(I,A2,O),22:(n(A2),I,O)}
X[20]=cross(X[13],X[19]); X[23]=cross(X[16],X[12]); X[24]=cross(X[17],X[7])
for b in lab[:16]:
    for i,j in itertools.combinations(b,2): assert dot(X[i],X[j])==O,(i,j)
orth=set((i,j) for i,j in itertools.combinations(range(25),2) if dot(X[i],X[j])==O)
print('16 bases on 25 rays exact; orthogonal pairs among them',len(orth))
# a as interval
a0=mp.findroot(lambda x:x**3+x**2-1,mp.mpf('.75')); a=iv.mpf([a0-mp.mpf(10)**-38,a0+mp.mpf(10)**-38])
assert (iv.mpf(a.a)**3+iv.mpf(a.a)**2-1).b<0 and (iv.mpf(a.b)**3+iv.mpf(a.b)**2-1).a>0
ev=lambda x: iv.mpf(x[0])+a*x[1]+a*a*x[2]
Y={}
for k in X:
    v=[ev(x) for x in X[k]]; l=iv.sqrt(sum(x*x for x in v)); Y[k]=[x/l for x in v]
# the 17th base: 25 perp 12, 26 perp 20, 27 perp 7.  Cayley-type parametrisation around the numerical base, Krawczyk step
B0=[[.682055874,1.,.293392956],[1.,-.553384037,-.438564848],[.200521332,-.430159709,1.]]
def gs(M):
    out=[]
    for v in M:
        for w in out: d=sum(x*y for x,y in zip(v,w)); v=[x-d*y for x,y in zip(v,w)]
        l=mp.sqrt(sum(x*x for x in v)); out.append([x/l for x in v])
    return out
B0=gs([[mp.mpf(x) for x in v] for v in B0])
def rotq(q,B,m):  # exact orthogonal: quaternion (1,q)
    x,y,z=q; N=1+x*x+y*y+z*z
    R=[[1+x*x-y*y-z*z,2*(x*y-z),2*(x*z+y)],[2*(x*y+z),1-x*x+y*y-z*z,2*(y*z-x)],[2*(x*z-y),2*(y*z+x),1-x*x-y*y+z*z]]
    return [[sum(R[i][k]*v[k] for k in range(3))/N for i in range(3)] for v in B],N,R
tg=[12,20,7]
mid=lambda t: mp.mpf(t.a+t.b)/2 if False else (mp.mpf(t.a)+mp.mpf(t.b))/2
Ym={k:[mid(x) for x in Y[k]] for k in Y}
F=lambda x,y,z:[sum(p*q for p,q in zip(rotq((x,y,z),B0,mp)[0][i],Ym[tg[i]])) for i in range(3)]
s=mp.findroot(F,(0,0,0)); s=[s[i] for i in range(3)]
# recentre base at the solution, then Krawczyk on G_i(q)=N*<R(q) b_i, y_i> over |q|<=rho
B1=rotq(s,B0,mp)[0]; B1=gs(B1)
# make B1 exactly orthonormal: from a rational quaternion, in intervals
def quat(M):
    t=mp.sqrt(1+M[0][0]+M[1][1]+M[2][2]); return ((M[2][1]-M[1][2])/t**2,(M[0][2]-M[2][0])/t**2,(M[1][0]-M[0][1])/t**2)
det=mp.det(mp.matrix(B1)); sg=1 if det>0 else -1
C=[[B1[j][i]*(sg if j==2 else 1) for j in range(3)] for i in range(3)]
Q=quat(C); E=[[iv.mpf(int(i==j)) for i in range(3)] for j in range(3)]
Bi=rotq([iv.mpf(q) for q in Q],E,iv)[0]
def G(q): 
    R=rotq(q,Bi,iv)[2]; return [sum(sum(R[i][k]*Bi[b][k] for k in range(3))*Y[tg[b]][i] for i in range(3)) for b in range(3)]
rho=mp.mpf(10)**-25; box=[iv.mpf([-rho,rho])]*3
# derivative of G in intervals (quadratic polynomial in q): use exact formula
def dG(q):
    x,y,z=q; D=[[[2*x,2*y,2*z],[2*y,2*x,-2+0*x],[2*z,2+0*x,2*x]],[[-2*y,2*x,2+0*x],[2*x,2*y,2*z],[-2+0*x,2*z,2*y]],[[-2*z,-2+0*x,2*x],[2+0*x,-2*z,2*y],[2*x,2*y,2*z]]]
    return [[sum(sum(D[d][i][k]*Bi[b][k] for k in range(3))*Y[tg[b]][i] for i in range(3)) for d in range(3)] for b in range(3)]
J=dG(box); Jm=mp.matrix(3,3)
for i in range(3):
    for j in range(3): Jm[i,j]=mid(J[i][j])
Ji=Jm**-1; g=G([iv.mpf(0)]*3); ok=True
for i in range(3):
    k=-sum(iv.mpf(Ji[i,j])*g[j] for j in range(3))
    for j in range(3): k+=(iv.mpf(int(i==j))-sum(iv.mpf(Ji[i,l])*J[l][j] for l in range(3)))*box[j]
    ok&= mp.mpf(k.a)>-rho and mp.mpf(k.b)<rho
assert ok; print('17th base exists: Krawczyk step inside the box of radius 1e-25; det J',mp.nstr(mp.det(Jm),5))
Z=rotq(box,Bi,iv)[0]
for i in range(3): Y[25+i]=Z[i]
orth|={(25,26),(25,27),(26,27),(12,25),(20,26),(7,27)}
print('rays',len(Y),'orthogonal pairs',len(orth))
half=iv.mpf(1)/2; lo=lambda t:mp.mpf(t.a); hi=lambda t:mp.mpf(t.b)
D={}
for i,j in itertools.combinations_with_replacement(range(28),2): D[i,j]=D[j,i]=sum(x*y for x,y in zip(Y[i],Y[j]))
assert all(hi(D[i,j]**2)<1-mp.mpf(10)**-4 for i,j in itertools.combinations(range(28),2)); print('28 different rays')
assert all(not(lo(D[i,j])<=0<=hi(D[i,j])) for i,j in itertools.combinations(range(28),2) if (i,j) not in orth)
stat=dict(cands=0,hull=0,low=0,base=0); mg=mp.mpf(9); mh=mp.mpf(9)
drop=int(sys.argv[1]) if len(sys.argv)>1 else None  # control: leave out one base
labk=[b for i,b in enumerate(lab) if i!=drop]
def handle(u2,c):  # u2: unnormalised u with <u2,v>=1 on the active rays; |u2|^2=1/c
    global mg
    best=mp.mpf(9)
    for b in labk:
        m=max(hi(sum(x*y for x,y in zip(u2,Y[r]))**2) for r in b)  # relative to value 1 on the active rays
        best=min(best,m)
    if best<1: stat['base']+=1; mg=min(mg,1-best); return
    raise SystemExit('FAIL')
R=sorted(set(sum(labk,[])))
for i in R: stat['cands']+=1; handle(Y[i],1)
isO=lambda i,j:(i,j) in orth
for i,j in itertools.combinations(R,2):
    if isO(i,j): continue
    for s in (1,-1):
        stat['cands']+=1; d=D[i,j]*s
        c=(1+d)/2
        if hi(c)<0.5: stat['low']+=1; mh=min(mh,.5-hi(c)); continue
        u=[(x+s*y)/(1+d) for x,y in zip(Y[i],Y[j])]; handle(u,c)
for i,j,k in itertools.combinations(R,3):
    if isO(i,j) or isO(i,k) or isO(j,k): continue
    # signs: all three pairwise products must be positive, otherwise c<=1/2: if <v,w><=0 then x_v,x_w both >1/2 with same sign of <u,.> impossible
    if lo(D[i,j]*D[i,k]*D[j,k])<=0: stat['low']+=4; stat['cands']+=4; continue
    stat['cands']+=4; stat['low']+=3
    s=1 if lo(D[i,j])>0 else -1; t=1 if lo(D[i,k])>0 else -1
    p,q,r=D[i,j]*s,D[i,k]*t,D[j,k]*s*t
    det=1+2*p*q*r-p*p-q*q-r*r
    # det=0 (coplanar rays): no such u with c>0; excluded below by a negative weight
    l=[(1-r*r-p*(1-q)*1-q+q*0+p*r*0)*0]*3
    # solve Gram*l=1 by Cramer
    l0=(1-r*r)-(p-q*r)-(q-p*r); l1=(1-q*q)-(p-q*r)-(r-p*q); l2=(1-p*p)-(q-p*r)-(r-p*q)
    if min(hi(l0),hi(l1),hi(l2))<0: stat['hull']+=1; continue
    if lo(det)<=0: raise SystemExit('FAIL det')
    l0,l1,l2=l0/det,l1/det,l2/det; u=[l0*x+s*l1*y+t*l2*z for x,y,z in zip(Y[i],Y[j],Y[k])]
    ic=l0+l1+l2  # 1/c
    if lo(ic)>2: stat['low']+=1; mh=min(mh,.5-1/lo(ic)); continue
    handle(u,1/ic)
print('candidates',stat,'smallest relative margin of the failing base',mp.nstr(mg,6),'smallest 1/2-c',mp.nstr(mh,6)); print('COVER PROVED (interval arithmetic)')
