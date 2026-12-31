"""057zzbd. Check all surviving charts over exact number fields."""
import sys
import math
from itertools import combinations
from functools import reduce
from pair_coordinates import sp, x, y, c, s, charts, construct, seeds, graph
from singleton_obstructions import colours


class Field:
    # Integers in the fixed monogenic order Z[theta] suffice after
    # clearing a scalar denominator per ray and one in the metric.
    def __init__(self, i, V):
        P,A,B,D = charts[i]
        self.l = l = int(sp.Poly(P,s).LC())
        self.d = d = sp.degree(P,s)
        self.Q = Q = sp.expand(l**(d-1)*P.subs(s,s/l))
        self.q = tuple(map(int,sp.Poly(Q,s).all_coeffs()[::-1]))
        assert self.expression(self.q)==Q and self.q[d]==1
        self.zero = (0,)*d
        self.one = (1,)+self.zero[1:]
        def elem(t):
            r = sp.Poly(t,s,domain=sp.QQ)
            assert r.degree()<d
            return tuple(r.nth(k)/l**k for k in range(d))

        def integral(u):
            m = math.lcm(*(int(w.q) for v in u for w in v))
            assert all((m*w).is_integer for v in u for w in v)
            return tuple(tuple(int(m*w) for w in v) for v in u)
        self.metric = integral([elem(t) for t in (1,B,A)])
        self.adj = [self.mul(self.metric[k-2],self.metric[k-1]) for k in range(3)]
        powers = [[elem(1),elem(t)] for t in (A,B,D)]

        def term(a):
            p = elem(1)
            for u,k in zip(powers,a):
                while k>=len(u):
                    u.append(self.mul(u[-1],u[1]))
                p = self.mul(p,u[k])
            return p

        def evaluate(f):
            v = elem(0)
            for a,k in f.items():
                v = self.add(v,tuple(t*k for t in term(a)))
            return v
        self.V = [integral([evaluate(f) for f in V[j]]) for j in range(len(V))]

    def expression(self,p):
        return sum(a*s**j for j,a in enumerate(p))

    @staticmethod
    def add(a,b):
        return tuple(v+w for v,w in zip(a,b))

    def mul(self,a,b):
        d = self.d
        z = [0]*(2*d-1)
        for i,v in enumerate(a):
            for j,w in enumerate(b):
                z[i+j] += v*w
        for i in reversed(range(d,2*d-1)):
            for j in range(d):
                z[i-d+j] -= z[i]*self.q[j]
        return tuple(z[:d])

    def dot(self,u,v):
        return reduce(self.add,(self.mul(self.mul(a,b),m)
                                for a,b,m in zip(u,v,self.metric)))

    def cross(self,u,v):
        def det(k):
            a = self.mul(u[k-2],v[k-1])
            b = self.mul(u[k-1],v[k-2])
            return self.mul(self.adj[k],tuple(p-q for p,q in zip(a,b)))
        return tuple(det(k) for k in range(3))

    def angle(self):
        u,v = self.V[:2]
        t = sp.Symbol('t')
        f = self.expression(self.dot(u,v))**2-t*self.expression(self.dot(u,u))*self.expression(self.dot(v,v))
        return sp.Poly(sp.resultant(f,self.Q,s),t).sqf_part().as_expr()

    def orthogonal(self,u,v):
        return self.dot(u,v)==self.zero

    def distinct(self,u,v):
        return any(x!=self.zero for x in self.cross(u,v))


def collision(B,n):
    pivot = {}
    def remainder(w):
        while w.bit_length() in pivot:
            w ^= pivot[w.bit_length()]
        return w
    for b in B:
        p = remainder(sum(1<<j for j in b))
        if p:
            pivot[p.bit_length()] = p
    assert all(remainder(1<<j) for j in range(n))
    return {(i,j) for i,j in combinations(range(n),2)
            if not remainder((1<<i)+(1<<j))}


def trace9(B):
    D = [[int(bool(set(u)&set(v))) for u in B] for v in B]
    T = D
    for _ in range(8):
        T = [[sum(a*b for a,b in zip(u,v)) for u in T] for v in D]
    return sum(t[i] for i,t in enumerate(T))


def conjugate(K,B):
    # For chart 16, swapping labels m exchanges the two embeddings.
    m = [0,1,2,3,5,4,7,6,10,11,8,9,14,15,12,13,16,18,17,21,20,19,22,24,23]
    assert {tuple(sorted(m[j] for j in b)) for b in B}==set(B)
    assert K.q==(18,-10,1)
    D = [[K.dot(u,v) for v in K.V] for u in K.V]
    axes = (0,2,3)
    assert axes in B and all(D[1][j]!=K.zero for j in axes)

    def sigma(a):
        return a[0]+10*a[1],-a[1]

    def product(i,j,u,v):
        a,b = K.one,K.one
        for x,y in [(i,j),(j,u),(u,v),(v,i)]:
            a = K.mul(a,D[x][y])
            b = K.mul(b,D[x][x])
        return a,b

    for j in axes:
        for k in axes:
            for t in range(25):
                a,b = product(1,j,t,k)
                p,q = product(1,j,m[t],k)
                assert K.mul(a,sigma(q))==K.mul(b,sigma(p))


def verify(i,w):
    g,B = graph(w)
    assert len(g)==25 and len(B)==16
    assert [len(u) for u in g]==[2,2]+[4]*23
    V,_ = construct(g,seeds[i])
    K = Field(i,V)
    V = K.V
    extra = []
    G = [u.copy() for u in g]
    for j,k in combinations(range(25),2):
        assert K.distinct(V[j],V[k])
        if K.orthogonal(V[j],V[k]):
            if k not in g[j]:
                extra.append((j,k))
                G[j].add(k)
                G[k].add(j)
        else:
            assert k not in g[j]
    assert all(not G[j]&G[k] for j,k in extra)
    old = list(colours([sum(1<<j for j in u) for u in G],B))
    assert all(bool(m&1)==bool(m&2) for m in old)
    assert collision(B,25)=={(0,1)}
    for j in range(25):
        assert collision(B+[(j,25,26)],27)=={(0,1)}
    normals = [K.cross(V[j],V[k]) for j,k in extra]
    for (j,k),v in zip(extra,normals):
        contacts = {t for t,u in enumerate(V) if K.orthogonal(u,v)}
        assert contacts==({j,k,19} if i==5 else {j,k})
        A = B+[(j,k,25)]
        assert collision(A,26)=={(0,1)}
        for t in contacts-{j,k}:
            assert collision(A+[(t,25,26)],27)=={(0,1)}
    if i==5:
        assert extra==[(4,13)]
    elif i in (7,11):
        assert not extra
    else:
        (_,j),(_,k) = extra
        assert j==k and extra==[(0,j),(1,j)]
        assert K.distinct(*normals) and not K.orthogonal(*normals)
        assert collision(B+[(0,j,25),(1,j,26)],27)=={(0,1),(25,26)}
    if i==16:
        conjugate(K,B)
    return K,B,extra,old


if __name__ == '__main__':
    assert __debug__
    lines = sys.stdin.read().splitlines()
    assert len(lines)==20
    angles,graphs = set(),set()
    for i in charts:
        K,B,E,old = verify(i,lines[i])
        graphs.add(trace9(B))
        t = sp.Symbol('t')
        a = sp.Poly(K.angle(),t)
        assert a.is_irreducible and a.count_roots(0,1)==1
        angles.add(K.angle())
        print(i,trace9(B),E,len(old),sum(m&1 for m in old),K.angle(),flush=True)
    assert len(graphs)==8 and len(angles)==7
