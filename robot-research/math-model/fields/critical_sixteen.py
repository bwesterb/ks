"""049zzh. Critical 16-ray systems and disjoint smaller obstructions."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import sys
from sympy import Matrix, Poly, Rational, QQ, ZZ, factor_list, groebner, symbols
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.rings import ring

import two_yu_oh as yy
from critical_fifteen import plastic

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'valuations'))
sys.path.insert(0,str(HERE.parent/'three-colours'))
from path_polynomials import starts,equations
from seventeen import match

Z,X,Y=symbols('z x y')


def graph(line):
    n,*g=map(int,line.split())
    assert n==len(g)==16
    return g


def graphs():
    raw=(HERE/'critical_sixteen.txt').read_text().splitlines()
    ref=list(map(graph,raw))
    assert len(ref)==38
    todo=ref.copy()
    for line in sys.stdin:
        g=graph(line)
        i=next(i for i,f in enumerate(todo) if match(f,g))
        todo.pop(i)
    assert not todo
    return ref


def simplify(f):
    # x,y are positive, and the extra z if used is nonzero.
    g=1
    for p,e in factor_list(f)[1]:
        if not p.has(Z) and len({c>0 for c in Poly(p).coeffs()})==1:
            continue
        if p!=Z:
            g*=p
    return g


def reduce_system(eqs,gens):
    prev=None
    for _ in range(10):
        B=groebner([simplify(f) for f in eqs],*gens,domain=QQ)
        if B==prev:return list(B)
        prev=B
        eqs=list(B)
    raise RuntimeError(eqs)


def branches(g):
    adj=[set(yy.bits(row)) for row in g]
    E=next(starts(adj,2),None)
    if E is None:
        E=next(row for row in starts(adj,3) if row[0]==(0,11,7,12,1))
        assert not g[7]>>12&1
    R,z,x,y=ring("z,x,y",ZZ)
    key,steps=E
    eqs=[e.as_expr() for e in equations(key,steps,(R.zero,R.one,z,x,y))]
    B=reduce_system(eqs,(Z,X,Y) if len(key)==5 else (X,Y))
    if B==[1]:return
    assert len(key)==4 and len(B)==2
    if B[0].diff(X)==1:
        u=Y
        h=X-B[0]
        v=Y
        f=B[1]
    else:
        assert B[1].diff(Y)==1
        u=X
        h=X
        v=Y-B[1]
        f=B[0]
    assert set().union(h.free_symbols,v.free_symbols,f.free_symbols)<={u}
    for p,d in factor_list(f)[1]:
        K=MonogenicFiniteExtension(Poly(p,u,domain=QQ))
        x0=K.convert(h)
        y0=K.convert(v)
        if x0 and y0:
            yield E,K,x0,y0


def positive(t,a,b):
    # Interval Horner evaluation for an element in the power basis.
    lo=hi=0
    for r in t.rep.to_list():
        vals=lo*a,lo*b,hi*a,hi*b
        lo=Rational(r)+min(vals)
        hi=Rational(r)+max(vals)
    assert hi<0 or lo>0
    return bool(lo>0)


def number(K,h,u):
    intervals=K.modulus.intervals(eps=Rational(1,10**8))
    return sum(positive(h,a,b) and positive(u,a,b) for (a,b),m in intervals)


class Model:
    def __init__(self,K,x,y):
        self.K=K
        self.metric=x,y,K.one

    def cross(self,u,v):
        a,b,c=u
        d,e,f=v
        x,y,_=self.metric
        return self.norm((y*(b*f-c*e),x*(c*d-a*f),x*y*(a*e-b*d)))

    def norm(self,w):
        z=next(x for x in w if x)
        return tuple(x/z for x in w)

    def dot(self,u,v):
        return sum((t*a*b for a,b,t in zip(u,v,self.metric)),self.K.zero)

    def angle(self,u,v):
        d=self.dot(u,v)
        return d*d/(self.dot(u,u)*self.dot(v,v))

    def graph(self,V):
        g=[0]*len(V)
        for i,j in combinations(range(len(V)),2):
            if not self.dot(V[i],V[j]):
                g[i]|=1<<j
                g[j]|=1<<i
        return g

    def generate(self,g,E):
        key,steps=E
        O,I=self.K.zero,self.K.one
        V=[None]*len(g)
        a,b,u,v=key
        V[a]=(I,O,O)
        V[b]=(O,I,O)
        V[u]=(O,I,I)
        V[v]=(I,O,I)
        for i,j,k,m in steps:
            if V[j]==V[k]:return
            V[i]=self.cross(V[j],V[k])
        if len(set(V))==len(V) and self.graph(V)==g:return V

    def complete(self,g,V):
        T={self.cross(V[i],V[j]) for i,j in combinations(range(len(g)),2)
           if g[i]>>j&1}-set(V)
        P=V+sorted(T,key=str)
        A={(i,j):signature(self.angle(v,w),self.K) for i,v in enumerate(P)
           for j,w in enumerate(P) if i<j}
        return P,A


def signature(x,K):
    if x.rep.degree()<=0:return (1,-K.to_sympy(x))
    M=[]
    y=x
    for j in range(K.rank):
        t=y.rep.to_list()
        M.append([0]*(K.rank-len(t))+t)
        y*=K.generator
    return tuple(Matrix([r[::-1] for r in M]).charpoly().all_coeffs())


def fifteen():
    K=MonogenicFiniteExtension(Poly(Y**3-Y-1,Y,domain=QQ))
    g=Model(K,K.one,K.generator)
    def conv(x):
        return sum((K.convert(t)*K.generator**j for j,t in enumerate(x)),K.zero)
    V=[g.norm(tuple(conv(x) for x in v)) for v in plastic()]
    P,A=g.complete(g.graph(V),V)
    free={3,4,7,8,10,12}
    labels=[]
    for i,p in enumerate(P):
        if i<15:labels.append({i}&free)
        else:labels.append({k for k in free if not g.dot(p,V[k])})
    return labels,A


def largest(B,labels,C):
    # For B16 and B15 disjoint, retain only coincidences serving at
    # least one uncovered label of B15.
    n=1+max(j for i,j in B)
    candidates=[(i,j) for i in range(len(labels)) if labels[i]
                for j in range(n) if (i>=15)!=(j>=16)]
    adj=[]
    for k,(i,j) in enumerate(candidates):
        row=set()
        for l in range(k+1,len(candidates)):
            a,b=candidates[l]
            if a!=i and b!=j and C[tuple(sorted((i,a)))]==B[tuple(sorted((j,b)))]:
                row.add(l)
        adj.append(row)
    def visit(choices,hit):
        yield len(hit)
        for k in choices:
            yield from visit(choices&adj[k],hit|labels[candidates[k][0]])
    return max(visit(set(range(len(candidates))),set()))


def menus():
    bodies=[v for v in yy.Y if all(v)]
    groups=[[u]+[c for c in yy.C if yy.dot(u,c)==0] for u in bodies]
    for i,j in permutations(range(4),2):
        for x in groups[i]:
            for y in groups[j]:
                if (x,y)==min((yy.act(x,g),yy.act(y,g)) for g in yy.symmetry):
                    yield x,y,Fraction(yy.dot(x,y)**2,yy.dot(x,x)*yy.dot(y,y))


def joins(A,menu):
    for (i,j),m in A.items():
        if len(m)!=2:continue
        for u,v,r in menu:
            if r!=-m[1] or (i<16)!=(u in yy.C) or (j<16)!=(v in yy.C):
                continue
            yield i,j,u,v


def root_fields(K,w):
    # T is a signed square root of w over K.
    T=symbols('t')
    if K.rank==1:
        f=T**2-K.to_sympy(w)
        lift=0
    else:
        assert K.rank==2 and w.rep.degree()==1
        a,b=w.rep.to_list()
        lift=(T**2-b)/a
        f=K.modulus.as_expr().subs(K.modulus.gens[0],lift)
    for p,d in factor_list(f)[1]:
        N=MonogenicFiniteExtension(Poly(p,T,domain=QQ))
        def conv(z):
            return N.convert(K.to_sympy(z).subs(K.modulus.gens[0],lift))
        assert N.generator**2==conv(w)
        yield N,conv


def orient(g,V,a,b,u,v,size=16):
    K=g.K
    x,y=V[a],V[b]
    p,q,r=g.dot(x,x),g.dot(x,y),g.dot(y,y)
    A=K.convert(yy.dot(u,u))
    D=K.convert(yy.dot(u,v))
    k=A*q/(p*D)
    w=g.metric[0]*g.metric[1]*p/A
    m=yy.cross(tuple(j*t for j,t in zip(x,g.metric)),tuple(j*t for j,t in zip(y,g.metric)))
    n=yy.cross(u,v)
    s=g.dot(m,m)
    det=p*r-q*q
    assert k*k*w==A*s/p/K.convert(yy.dot(n,n))
    R=[]
    for z in V[:size]:
        d=g.dot(x,z)
        e=g.dot(y,z)
        alpha=(r*d-q*e)/det
        beta=k*(p*e-q*d)/det
        gamma=k*g.dot(m,z)/s
        R.append((alpha,beta,gamma))
    for N,cv in root_fields(K,w):
        G=Model(N,N.one,N.one)
        W=[G.norm(tuple(N.convert(t) for t in y)) for y in yy.Y]
        for alpha,beta,gamma in R:
            h,j,l=cv(alpha),cv(beta),cv(gamma)*N.generator
            W.append(G.norm(tuple(h*i+j*s+l*t for i,s,t in zip(u,v,n))))
        yield G,W


def uncovered(H):
    return [i for i,h in enumerate(H) if not any(H[j]&h for j in yy.bits(h))]


def last_two(G,W):
    H=G.graph(W)
    y,z=[j for j in uncovered(H) if j<13]
    N=0
    for p in yy.bits(H[y]):
        x=G.cross(W[y],W[p])
        assert x not in W
        for q in yy.bits(H[z]):
            r=G.cross(W[z],W[q])
            assert r!=x and r not in W
            h=H.copy()+[0,0]
            M=W+[x,r]
            for j in (29,30):
                for l in range(j):
                    if not G.dot(M[j],M[l]):
                        h[j]|=1<<l
                        h[l]|=1<<j
            assert len(uncovered(h))>=2
            N+=1
    return N


def main():
    menu=list(menus())
    reference=fifteen()
    degrees=Counter()
    for i,H in enumerate(graphs()):
        F=[]
        for E,K,h,u in branches(H):
            g=Model(K,h,u)
            V=g.generate(H,E)
            if V is None:continue
            assert number(K,h,u)==1
            F.append((g,V))
        if not F:continue
        assert len(F)==1
        g,V=F[0]
        degrees[g.K.rank]+=1
        P,A=g.complete(H,V)
        assert largest(A,*reference)<=3
        nj=nr=nd=nt=0
        for a,b,v,w in joins(A,menu):
            nj+=1
            for G,W in orient(g,P,a,b,v,w):
                nr+=1
                if len(set(W))<29:continue
                nd+=1
                nt+=last_two(G,W)
        print(i,g.K.rank,nj,nr,nd,nt,flush=True)
    print("degrees",sorted(degrees.items()))


if __name__=="__main__":
    main()
