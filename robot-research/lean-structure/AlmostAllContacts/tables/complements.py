# Exact rational arithmetic for the few tables that need more than search.cpp.  A table s of n bases: n*n characters, slot 0-2, . (no contact) or ? (not known yet).
#   certificate(s): the line of SevenList.lean for a table of seven bases (rule: equal costs have equal complements)
#   plain(s, n):    an ordinary certificate of logarithms, for one leaf of a tree
from fractions import Fraction as Fr
from math import lcm
rot=lambda x:x//3*3+(x%3+1)%3
def idn(x,y): return 27*x+y if x<y else 27*y+x
def run(s,n=7,only=False):
    t=[[None if i==j else -1 if s[n*i+j]=='?' else (3 if s[n*i+j]=='.' else int(s[n*i+j])) for j in range(n)] for i in range(n)]
    def nz(x,y):    # is the product of the rays x and y not zero?  None = not known yet
        p,q=t[x//3][y//3],t[y//3][x//3]
        if p==3 or (p>=0 and p!=x%3) or (q>=0 and q!=y%3): return True
        return False if p>=0 and q>=0 else None
    E=[]
    def eq(x,y,j):  # the equation (x, y, j); it is used if everything in it is known and it has two terms
        T=[]; F=[]
        if j==9:
            a,b,c,d=rot(x),rot(rot(x)),rot(y),rot(rot(y)); F=[((a,c),(b,d)),((a,d),(b,c))]
        else: F=[((x,z),(z,y)) for z in range(3*j,3*j+3)]
        if x//3!=y//3: F.append(((x,y),))
        for f in F:
            v=[nz(*g) for g in f]
            if False in v: continue
            if None in v: return
            T.append([idn(*g) for g in f])
        if len(T)==2:
            r={}
            for d in T[0]: r[d]=r.get(d,0)+1
            for d in T[1]: r[d]=r.get(d,0)-1
            r={k:v for k,v in r.items() if v}
            if r: E.append((('e',j+16*(y+32*x)),r))
    for x in range(3*n):
        for y in range(x+1,3*n):
            for j in range(n):
                if j not in (x//3,y//3): eq(x,y,j)
            if x//3!=y//3: eq(x,y,9)
    comp={}
    for i in range(n if '?' not in s else 0):
        for j in range(n):
            if i!=j and t[i][j]!=3:
                x=3*i+t[i][j]; q=[3*j+b for b in range(3) if b!=t[j][i]]
                comp[idn(x,q[0])]=(idn(x,q[1]),x,q[0],q[1]); comp[idn(x,q[1])]=(idn(x,q[0]),x,q[1],q[0])
    def elim(eqs,mx=False):
        rows=[]  # (pivot,row,prov)
        def red(r,p):
            r=dict(r);p=dict(p)
            for pv,q,pp in rows:
                c=r.get(pv)
                if c:
                    for k,v in q.items():
                        z=r.get(k,0)-c*v
                        if z: r[k]=z
                        else: r.pop(k,None)
                    for k,v in pp.items():
                        z=p.get(k,0)-c*v
                        if z: p[k]=z
                        else: p.pop(k,None)
            return r,p
        for nm,r in eqs:
            r,p=red({k:Fr(v) for k,v in r.items()},{nm:Fr(1)})
            if not r: continue
            pv=(max if mx else min)(r); c=r[pv]; r={k:v/c for k,v in r.items()}; p={k:v/c for k,v in p.items()}
            for z in range(len(rows)):
                a,q,pp=rows[z]; c=q.get(pv)
                if c:
                    q=dict(q);pp=dict(pp)
                    for k,v in r.items():
                        w=q.get(k,0)-c*v
                        if w: q[k]=w
                        else: q.pop(k,None)
                    for k,v in p.items():
                        w=pp.get(k,0)-c*v
                        if w: pp[k]=w
                        else: pp.pop(k,None)
                    rows[z]=(a,q,pp)
            rows.append((pv,r,p))
        return rows,red
    allv=sorted({k for _,r in E for k in r})
    def dead(rows):
        for pv,r,p in rows:
            if all(v>0 for v in r.values()): return r,p
        # exact simplex: a combination of the variables with positive coefficients that is 0 (sum of the coefficients 1)
        piv={pv:(r,p) for pv,r,p in rows}; free=[v for v in allv if v not in piv]; K=len(free); col={}
        for v in allv: col[v]=[Fr(1 if v==f else 0) for f in free] if v not in piv else [-piv[v][0].get(f,Fr(0)) for f in free]
        vs=[];seen=set()
        for v in allv:
            m=max(abs(z) for z in col[v]) if K else 0
            if m==0: return {v:Fr(1)},piv[v][1]
            q=tuple(z/m for z in col[v])
            if q not in seen: seen.add(q); vs.append(v)
        R=K+1; T=[[col[v][k] for v in vs]+[Fr(0)] for k in range(K)]+[[Fr(1)]*len(vs)+[Fr(1)]]; bas=[None]*R; N=len(vs)
        while True:
            ob=[sum(T[k][z] for k in range(R) if bas[k] is None) for z in range(N+1)]
            if ob[N]==0: break
            e=next((z for z in range(N) if ob[z]>0),None)
            if e is None: return None
            q=None
            for k in range(R):
                if T[k][e]>0:
                    c=(T[k][N]/T[k][e],0 if bas[k] is None else 1,bas[k] or 0)
                    if q is None or c<q[0]: q=(c,k)
            if q is None: return None
            q=q[1]; d=T[q][e]; T[q]=[z/d for z in T[q]]
            for k in range(R):
                if k!=q and T[k][e]:
                    c=T[k][e]; T[k]=[a-c*b for a,b in zip(T[k],T[q])]
            bas[q]=e
        lam={vs[bas[k]]:T[k][N] for k in range(R) if bas[k] is not None and T[k][N]>0}
        p={}
        for v,c in lam.items():
            if v in piv:
                for z,w in piv[v][1].items():
                    p[z]=p.get(z,0)+c*w
        return lam,{k:v for k,v in p.items() if v}
    E.sort(key=lambda e:sum(abs(v) for v in e[1].values()))
    rows,red=elim(E)
    if only: return dead(rows)
    assert dead(rows) is None
    keys=sorted(comp); nf={}; C=[]
    for k in keys:
        r,p=red({k:Fr(1)},{}); f=tuple(sorted(r.items()))
        if f in nf:
            k0,p0=nf[f]; a,b=comp[k][0],comp[k0][0]
            if a!=b:
                row={a:1,b:-1}
                if red(row,{})[0]:
                    pr={z:p0.get(z,0)-p.get(z,0) for z in sorted(set(p)|set(p0))}  # k-k0 = sum pr
                    C.append((('c',k,k0),row,{z:v for z,v in pr.items() if v}))
        else: nf[f]=(k,p)
    use=C[:]
    def f(us):
        return dead(elim([(c[0],c[1]) for c in us]+E)[0])
    assert f(use)
    for c in C:
        u=[z for z in use if z is not c]
        if f(u): use=u
    r,p=f(use)
    def ints(p,*o):
        D=1
        for v in list(p.values())+[v for q in o for v in q.values()]: D=lcm(D,v.denominator)
        return D
    def pack(p,D):
        es=[(k[1],int(v*D)) for k,v in p.items() if k[0]=='e']; W=max([abs(v) for _,v in es]+[1]).bit_length(); w=0;pos=0
        for e,v in es:
            w|=(e|(1<<14 if v>0 else 0)|abs(v)<<15)<<pos; pos+=15+W
        return W,len(es),w
    items=[]
    for c in use:
        D=ints(c[2]); W,m,w=pack(c[2],D); k,k0=c[0][1],c[0][2]; v=p.get(c[0],Fr(0))
        items.append((W,m,w,D)+comp[k][1:]+comp[k0][1:]+(v,))
    D=ints(p,r); W,m,w=pack(p,D)
    its=['⟨%s, %d, %s⟩'%(', '.join(map(str,i[:-1])),abs(int(i[-1]*D)),'true' if i[-1]>0 else 'false') for i in items]
    pos=[(k//27,k%27,int(v*D)) for k,v in r.items()]
    T=0
    for i in range(n):
        for j in range(n):
            if i!=j: T|=(t[i][j]+1)<<(3*(9*i+j))
    return T,its,W,m,w,pos,len(use)
def plain(s,n):
    """an ordinary certificate of logarithms (no complements), found with exact arithmetic, as the number read by certOK"""
    z=run(s,n,True)
    if z is None: raise SystemExit('no certificate for the table '+s)
    r,p=z
    D=1
    for v in list(p.values())+list(r.values()): D=lcm(D,v.denominator)
    es=[(k[1],int(v*D)) for k,v in p.items()]; ps=[(k,int(v*D)) for k,v in r.items()]
    W=max(abs(v) for _,v in es+ps).bit_length(); assert len(es)<256 and len(ps)<256
    w=1|len(es)<<2|len(ps)<<10|W<<18; pos=26
    for k,v in ps: w|=(k%27|(k//27)<<5|v<<10)<<pos; pos+=10+W
    for e,v in es: w|=(e|(1<<14 if v>0 else 0)|abs(v)<<15)<<pos; pos+=15+W
    return w
def certificate(s):
    T,its,W,m,w,pos,k=run(s)
    return '(%d, [%s], %d, %d, %d, [%s])'%(T,', '.join(its),W,m,w,', '.join('(%d, %d, %d)'%p for p in pos))
