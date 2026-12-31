"""049zze. Two Yu–Oh copies in a covered family of at most 31 rays."""
from collections import Counter
from fractions import Fraction as F
import itertools as I, math

def norm(v):
    g=math.gcd(*v)
    if next(a for a in v if a)<0:g=-g
    return tuple(x//g for x in v)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


Y=sorted({norm(v) for v in I.product((-1,0,1),repeat=3) if any(v)})
C=sorted({norm(tuple(x*y for x,y in zip(u,d))) for u in I.permutations((1,1,2))
          for d in I.product((-1,1),repeat=3)})
Z=Y+C
perms=tuple(I.permutations(range(3)))
symmetry=tuple(I.product(perms,I.product((-1,1),repeat=3)))


def act(u,ps):
    p,s=ps
    return norm([u[j]*sign for j,sign in zip(p,s)])


def orbits(z,P=Z):
    stabilizer=[g for g in symmetry if act(z,g)==z]
    return [p for p in P if p!=z and p==min(act(p,g) for g in stabilizer)]


def sqrt_parts(n):
    k=n.numerator*n.denominator
    assert k>0
    d=1
    for i in range(2,math.isqrt(k)+1):
        while k%(i*i)==0:
            k//=i*i
            d*=i
    return k,F(d,n.denominator)


def matrix(z,p,v,q):
    a,d,b,e=dot(z,z),dot(z,p),dot(v,v),dot(v,q)
    lam,mu=a*dot(p,p)-d*d,b*dot(q,q)-e*e
    assert lam*mu>0
    u=[a*x-d*y for x,y in zip(p,z)]
    n=cross(z,p)
    w=[b*x-e*y for x,y in zip(q,v)]
    m=cross(v,q)
    r=F(-d*e,b*lam)
    S=F(a*mu,b*b*lam)-a*r*r
    if S<0:return
    h=F(b,a)
    # L = z v^t/b + (r u+s n) w^t/mu + eps sqrt(h) (a r n-s u) m^t/mu.
    roots=[F(1),S,h,S*h]
    terms=[(1,F(0)) if x==0 else sqrt_parts(x) for x in roots]
    field=tuple(sorted(set(t for t,x in terms)))
    assert field[0]==1 and len(field) in (1,2,4)
    coeff=[]
    for i,j in I.product(range(3),repeat=2):
        terms_ij=(F(z[i]*v[j],b)+r*u[i]*w[j]/mu, F(n[i]*w[j],mu),
                  r*a*n[i]*m[j]/mu,F(-u[i]*m[j],mu))
        coeff.append([(field.index(t),f*g) for (t,f),g in zip(terms,terms_ij)])
    den=math.lcm(*(x.denominator for row in coeff for k,x in row))
    for sign in ([1,-1] if S else [1]):
        for eps in (1,-1):
            rows=[]
            for row in coeff:
                entry=[0]*len(field)
                for (i,c),s in zip(row,(1,sign,eps,eps*sign)):
                    entry[i]+=int(c*den)*s
                rows.append(entry)
            g=math.gcd(*(a for row in rows for a in row))
            yield field,tuple(tuple(a//g for a in row) for row in rows)


def positive(x):
    return tuple(-a for a in x) if next((a for a in x if a),1)<0 else x


def key(field,mat):
    # Entrywise sign ambiguity for a real orthogonal 3x3 matrix is absorbed
    # by row and column signs. Allow also interchange of the two systems.
    v=tuple(map(positive,mat))
    k=min(tuple(sorted(tuple(v[3*i+j] for j in p) for i in range(3))) for p in perms)
    l=min(tuple(sorted(tuple(v[3*i+j] for i in p) for j in range(3))) for p in perms)
    return field,min(k,l)


def rotations():
    choices=[(z,p) for z in orbits_1 for p in orbits(z)]
    orientations={}
    for (z,p),(v,q) in I.combinations_with_replacement(choices,2):
        for L in matrix(z,p,v,q):
            orientations.setdefault(key(*L),L)
    z=(1,2,3)
    for p in C:
        for q in Y:
            if all(q) and dot(z,p)==dot(z,q)==0:
                for L in matrix(z,p,z,q):
                    orientations.setdefault(key(*L),L)
    return list(orientations.values())


orbits_1=[(0,0,1),(0,1,1),(1,1,1),(1,1,2)]


class Geometry:
    def __init__(self,L):
        field,W=L
        self.field=field
        m=len(field)
        self.zero=(0,)*m
        self.one=(1,)+(0,)*(m-1)
        self.m=m
        # Products of two independent square roots reduce to the third.
        self.table=[[(j,i^j,math.gcd(field[j],field[i^j])) for j in range(m)] for i in range(m)]
        assert all(field[i]*field[j]==field[i^j]*math.gcd(field[i],field[j])**2
                   for i in range(m) for j in range(m))
        self.W=W
        self.Z=[tuple((v,)+(0,)*(m-1) for v in x)for x in Z]
        self.Z1=[self.trans(x) for x in Z]
        self.old=sorted(set(self.Z[:13]+self.Z1[:13]))
        self.body=sorted({T[i] for T in (self.Z,self.Z1) for i,v in enumerate(Y) if all(v)})

    def trans(self,x):
        return self.norm([tuple(dot(x,v) for v in zip(*self.W[j:j+3]))for j in range(0,9,3)])

    def mul(self,a,b):
        if self.m==1:return (a[0]*b[0],)
        if not any(a[1:]):return tuple(a[0]*x for x in b)
        if not any(b[1:]):return tuple(b[0]*x for x in a)
        return tuple(sum(a[i]*b[j]*k for i,j,k in row) for row in self.table)

    def norm(self,V):
        x=next(v for v in V if any(v))
        if self.m>1 and any(x[1:]):
            y=(x[0],-x[1]) if self.m==2 else (x[0],-x[1],x[2],-x[3])
            if self.m==4:
                t=self.mul(x,y)
                assert t[1]==t[3]==0
                y=self.mul(y,(t[0],0,-t[2],0))
            V=[self.mul(v,y) for v in V]
            assert not any(next(v for v in V if any(v))[1:])
        g=math.gcd(*(a for v in V for a in v))
        if next(v for v in V if any(v))[0]<0:g=-g
        return tuple(tuple(a//g for a in v)for v in V)

    def cross(self,A,B):
        return self.norm([tuple(a-b for a,b in zip(self.mul(A[i-2],B[i-1]),
                                                    self.mul(A[i-1],B[i-2])))
                          for i in range(3)])

    def edge(self,A,B):
        return not any(sum(row) for row in zip(*(self.mul(a,b) for a,b in zip(A,B))))

    def graph(self,V):
        G=[0]*len(V)
        for i,j in I.combinations(range(len(V)),2):
            if self.edge(V[i],V[j]):G[i]|=1<<j;G[j]|=1<<i
        return G

    def uncovered(self,V):
        G=self.graph(V)
        return [v for i,v in enumerate(V) if not any(g&G[i] and G[i]>>j&1 for j,g in enumerate(G))]

    def reduce(self):
        U=self.uncovered(self.old)
        assert set(U)<=set(self.body)
        self.uncovered_old=U
        self.size=31-len(self.old)
        S=sorted({self.cross(a,b) for a,b in I.combinations(U,2)}-set(self.old))
        R=[]
        for x in S:
            hits=[i for i,u in enumerate(U)if self.edge(x,u)]
            assert len(hits)==2
            t=sum(1<<i for i in hits if self.cross(x,U[i]) in self.old)
            R.append((hits,t))
        single=tuple(t for hits,t in R)
        both={}
        for i,j in I.combinations(range(len(S)),2):
            overlap=set(R[i][0])&set(R[j][0])
            if overlap and self.edge(S[i],S[j]):both[i,j]=1<<next(iter(overlap))
        m=len(U)
        self.possible=[]
        def walk(i,k,d,t):
            # Each further position can cover at most two of the u labels.
            u=m-t.bit_count()
            if k+(u+1)//2>self.size:return
            if i==len(S):
                if k+u<=self.size:self.possible.append((self.size-k-u,d,t))
                return
            walk(i+1,k,d,t)
            advance=t|single[i]
            for (p,q),e in both.items():
                if i==q and d>>p&1:advance|=e
            walk(i+1,k+1,d|1<<i,advance)
        walk(0,0,0,0)
        self.S=S
        self.spare=max([s for s,d,t in self.possible],default=-1)


def columns(H):
    n=len(H)
    T=sorted(set((1<<i)|(1<<j)|(H[i]&H[j]) for i,j in I.combinations(range(n),2)
                 if H[i]>>j&1 and H[i]&H[j]))
    assert all(t.bit_count()==3 for t in T)
    def run(R,D):
        while True:
            k=0
            for t in T:
                if t&D:continue
                q=R&t
                if not q:return
                if q&(q-1)==0:k=q;break
                if not k or q.bit_count()<k.bit_count():k=q
            if not k:yield D;return
            if k&(k-1)==0:
                D|=k;R&=~(k|H[k.bit_length()-1]);continue
            u=k&-k
            yield from run(R&~(u|H[u.bit_length()-1]),D|u)
            R^=u
    return list(run((1<<n)-1,0))


def complete(g,V,req=None):
    if req is None:req=V
    return sorted(set(V)|{g.cross(x,y) for x in req for y in V if g.edge(x,y)})


def bits(u):
    while u:
        b=u&-u
        yield b.bit_length()-1
        u^=b


def stable(g,Q):
    for i in range(4):
        T=complete(g,Q)
        if len(T)==len(Q):return Q
        Q=T
    raise ValueError("completion limit")


class Solve:
    def __init__(self,g,Q):
        self.g,self.Q=g,Q
        self.old=set(Q)
        self.G=g.graph(Q)
        self.options=columns(self.G)
        assert self.options
        self.ones=[sum(1<<j for j,t in enumerate(self.options) if t>>i&1)
                   for i in range(len(Q))]
        self.all=(1<<len(self.options))-1
        self.sup={}
        self.avoid={}
        self.n=Counter()

    def support(self,x):
        if x not in self.sup:
            self.sup[x]=sum(1<<i for i,y in enumerate(self.Q) if self.g.edge(x,y))
            self.avoid[x]=self.all
            for i in bits(self.sup[x]):self.avoid[x]&=~self.ones[i]
        return self.sup[x]

    def test(self,D):
        self.n[len(D)]+=1
        k=len(D)
        S=[self.support(x)for x in D]
        assert len(set(D))==k and not self.old.intersection(D)
        missing=[0]*k
        for i,s in enumerate(S):
            for a in bits(s):
                for b in bits(self.G[a]&s):
                    missing[i]|=self.all&~(self.ones[a]|self.ones[b])
        H=self.g.graph(D)
        T=[]
        for i,j in I.combinations(range(k),2):
            if H[i]>>j&1:
                if H[i]&H[j]:
                    T.append(((1<<i)|(1<<j)|(H[i]&H[j]),0))
                for p in bits(S[i]&S[j]):
                    T.append(((1<<i)|(1<<j),self.ones[p]))
        for R in range(1<<k):
            K=self.all
            for i in range(k):
                if R>>i&1:
                    if H[i]&R:K=0;break
                    K&=self.avoid[D[i]]
                else:
                    K&=~missing[i]
            if not K:continue
            for t,old in T:
                if not t&R:K&=old
            if K:return
        raise AssertionError((k,len(self.Q),D))

    def pairs(self,p,both):
        g=self.g
        out=set()
        for q in self.Q:
            if q==p:continue
            x=g.cross(p,q)
            if x in self.old:continue
            y=g.cross(p,x)
            assert y not in self.old
            if not both or self.support(y).bit_count()>=2:out.add(tuple(sorted((x,y))))
        return sorted(out)

    def verify(self,s,U):
        assert s in (1,2)
        A=[self.pairs(p,s==1) for p in U]
        if s==1:
            for a in A:
                for P in a:self.test(P)
            return
        for p in self.Q:
            for P in self.pairs(p,True):self.test(P)
        for a in A:
            for P in a:
                self.test(P)
                for x,y in (P,P[::-1]):
                    for j in bits(self.support(x)):
                        z=self.g.cross(x,self.Q[j])
                        if z!=y:self.test((*P,z))
        for a,b in I.combinations(A,2):
            for P,R in I.product(a,b):
                if not set(P)&set(R):self.test(P+R)


def runsmall(g):
    N=Counter()
    for s,k,t in g.possible:
        W=g.old+[v for j,v in enumerate(g.S)if k>>j&1]
        U=[v for j,v in enumerate(g.uncovered_old)if not t>>j&1]
        if s==0:
            Q=complete(g,W,U)
            assert columns(g.graph(Q))
            N[0]+=1
        else:
            Q=stable(g,W)
            sol=Solve(g,Q)
            sol.verify(min(s,2),U)
            N+=sol.n
            N[1]+=1
    return N


def exceptional(g):
    # Compare squared entries after normalisation, up to permuting rows
    # and columns or transposing. The sign argument in the note applies.
    rows=[]
    for a in g.W:
        u=g.mul(a,a)
        if any(u[1:]):return False
        rows.append(u[0])
    def form(M):
        a,b,c=M[:3]
        den=a+b+c
        if not den:return ()
        return min(tuple(sorted(tuple(F(M[3*i+j],den) for j in p)
                                for i in range(3))) for p in perms)
    return form(rows)==form([2,1,1,2,1,1,0,2,2])


def check():
    total,summary,costs=Counter(),Counter(),Counter()
    for i,L in enumerate(rotations()):
        g=Geometry(L)
        t=26-len(g.old)
        if t==13:
            summary[t,-2]+=1
            continue
        g.reduce()
        summary[t,g.spare]+=1
        if g.spare>2:
            assert exceptional(g) and t==3 and len(g.uncovered_old)==4
            assert len(g.S)==4 and all(s==4-k.bit_count() and not p
                                       for s,k,p in g.possible)
        costs.update(s for s,k,p in g.possible)
        total+=runsmall(g)
    print("intersection, maximum spare, matrices")
    for key,n in sorted(summary.items()):print(*key,n)
    print("spare counts",sorted(costs.items()))
    print("extension tests",sorted(total.items()))


if __name__=="__main__":
    check()
