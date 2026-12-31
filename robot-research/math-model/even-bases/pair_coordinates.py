"""057zzbd. Classify the last twenty small binary-pair lists exactly."""
from itertools import combinations
from math import prod
import sys
import sympy as sp
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
from binary_pair import graph


# Primitive parameter s, its irreducible equation, and X,Y,C in the chart.
s = sp.Symbol('s')
charts = {
    5: (4*s**3+4*s**2-1, 2*s**2+2*s, s, 2*s**2+s),
    6: (7*s**3+s**2-7*s-3, s, (7*s**2+s-2)/2, 0),
    7: (3*s**4-5*s**3-13*s**2-7*s-1, s, -6*s**3+13*s**2+20*s+5, 0),
    8: (3*s**2-4*s-16, s, 3*s/2-3, 3-3*s/4),
    9: (8*s**3-12*s**2-10*s+3, s, s**2-3*s+sp.Rational(5,4), 0),
    10: (s**3-4*s**2+5*s-3, s, 2*s**2-3*s+2, 0),
    11: (s**4-5*s**3-21*s**2-19*s-3, s, (5*s**3-31*s**2-66*s-20)/3, 0),
    16: (2*s**2-10*s+9, sp.Rational(7,2), s, (15-6*s)/7),
}
seeds = [
    [21,18,22,7,17], [12,15,19,10,18], [24,18,23,12,11],
    [17,21,24,13,18], [14,17,19,11,20], [18,15,19,12,22,16],
    [7,14,15,10,16], [22,23,24,13,17], [11,16,17,13,15,14],
    [21,19,22,17,10], [7,14,15,10,16], [15,20,21,13,19],
    [14,10,18,5,19], [4,8,9,6,12], [15,23,24,19,10],
    [5,10,11,13,16,9], [9,16,17,11,13,12], [17,9,16,8,11,12],
    [10,5,11,2,18], [10,18,22,9,12,13],
]
R, X, Y, C = ring('X,Y,C', ZZ)
x, y, c = sp.symbols('X Y C')


def normal(u,v):
    # Metric diag(1,Y,X). Multiply the ordinary cross by its adjugate.
    a = [p*(u[i-2]*v[i-1]-u[i-1]*v[i-2]) for i,p in enumerate((X*Y,X,Y))]
    h = a[0].gcd(a[1]).gcd(a[2])
    assert h
    return [p.exquo(h) for p in a]


def dot(u,v):
    return u[0]*v[0]+Y*u[1]*v[1]+X*u[2]*v[2]


def construct(g,seed):
    i,j,k,p,q = seed[:5]
    assert len(set(seed)) == len(seed)
    assert j in g[i] and {i,j} <= g[k] and p in g[j] and q in g[k]
    e,z = R.one,R.zero
    V = {i: [e,z,z], j: [z,e,z], k: [z,z,e], p: [e,z,e], q: [e,e,z]}
    if len(seed) == 6:
        t = seed[5]
        if t in g[p]:
            assert (g[p] & g[j]) - {t}
            V[t] = [-X,C,e]
        else:
            assert t in g[q] and (g[q] & g[k]) - {t}
            V[t] = [-Y,e,C]
    cost = {t: int(a>=3) for a,t in enumerate(seed)}
    residual = []
    while len(V) < len(g):
        options = []
        for t,u in enumerate(g):
            if t not in V and len(u & V.keys()) >= 2:
                h = sorted((cost[r],r) for r in u & V.keys())
                options.append((h[0][0]+h[1][0],t,[r for _,r in h]))
        d,t,(u,v,*extra) = min(options)
        V[t] = normal(V[u],V[v])
        cost[t] = d
        residual.extend(dot(V[t],V[w]).as_expr() for w in extra)
    return V, residual


def certain(f):
    # X,Y positive and C nonzero.
    if not f:
        return False
    p = sp.Poly(f,x,y,c)
    return len({t%2 for i,j,t in p.monoms()}) == 1 and (
        min(p.coeffs()) > 0 or max(p.coeffs()) < 0)


def clean(f,known=()):
    if not f:
        return sp.S.Zero
    a,parts = sp.factor_list(f)
    assert sp.expand(a*prod(p**k for p,k in parts)-f) == 0
    return sp.expand(prod((p for p,k in parts if not certain(p) and not any(
        sp.cancel(w/p).as_numer_denom()[1].is_number for w in known)),start=sp.S.One))


def eliminate(H,v):
    # Every simultaneous root annuls each resultant. Taking a gcd or
    # stopping after a subset of the resultants preserves necessity.
    H = sorted((f for f in H if f),key=lambda p: len(str(p)))
    if any(certain(f) for f in H):
        return sp.S.One
    nonzero = []
    for a,b in combinations(H,2):
        if sp.degree(a,v)==sp.degree(b,v)==0:
            continue
        h = sp.resultant(a,b,v)
        if h:
            nonzero.append(h)
            if len(nonzero) >= len(H)-1:
                break
    assert nonzero
    return clean(sp.gcd_list(nonzero))


def linear(H,i,v):
    h = H[i]
    assert sp.degree(h,v) == 1
    u, d = -h.subs(v,0), sp.diff(h,v)
    assert certain(d) or certain(u)
    # Neither u nor d vanishes, since d*v=u, v nonzero.
    K = []
    for j,f in enumerate(H):
        if j != i:
            a = sp.cancel(f.subs(v,u/d)).as_numer_denom()[0]
            K.append(clean(a,(u,d)))
    return K


def solve_over_field(H,v,P,q,answer):
    # Euclidean gcd in (Q[v]/P)[q].
    def reduce(f):
        return sp.Poly(f,v,q,domain=sp.QQ).rem(sp.Poly(P,v,q,domain=sp.QQ)).as_expr()

    def monic(f):
        if not f:
            return f
        a = sp.Poly(f,q).LC()
        return reduce(sp.invert(a,P,v)*f)

    def gcd(a,b):
        while b:
            d = sp.degree(b,q)
            while a and sp.degree(a,q) >= d:
                h = sp.Poly(a,q)
                a = reduce(a-h.LC()*b*q**(h.degree()-d))
            a,b = b,monic(a)
        return a

    h = sp.S.Zero
    for f in H:
        h = gcd(h,monic(reduce(f)))
    assert h
    while not h.subs(q,0):
        h = sp.cancel(h/q)
    assert reduce(h-q+answer) == 0


def root_sign(f,a,b):
    lo = hi = 0
    for k in sp.Poly(f,s).all_coeffs():
        terms = (lo*a,lo*b,hi*a,hi*b)
        lo,hi = min(terms)+k,max(terms)+k
    assert lo > 0 or hi < 0
    return lo > 0


def check(i,V,F):
    H = [clean(w) for w in F if w]
    if i in (0,1,2,3,4,12,13,14,18):
        assert eliminate(H, x if i in (2,13) else y) == 1
        return None
    if i == 15:
        assert sp.degree(H[0],c)>0
        assert clean(sp.resultant(H[0],H[1],c)) == 1
        return None
    if i in (17,19):
        K = linear(H,2 if i==17 else 0,c)
        assert eliminate(K, x if i==17 else y) == 1
        return None
    p,A,B,D = charts[i]
    assert sp.Poly(p,s).is_irreducible
    v = y if i in (5,16) else x
    P = p.subs(s,v)
    if i == 16:
        assert all(sp.degree(f,c)>0 for f in H)
        K = [clean(sp.resultant(f,h,c)) for f,h in combinations(H,2)]
        assert clean(eliminate(K,y)) == 2*x-7
        assert clean(eliminate(K,x)) == P
        solve_over_field([h.subs(x,A) for h in H],v,P,c,D.subs(s,v))
    elif i in (5,8):
        u = x if i==5 else y
        K = linear(H,0,u)
        assert eliminate(K,c) == P
        solve_over_field(K,v,P,c,D.subs(s,v))
        assert not sp.rem(H[0].subs({x:A,y:B,c:D}),p,s)
    else:
        assert eliminate(H,y) == P
        solve_over_field(H,v,P,y,B.subs(s,v))
    roots = []
    for (a,b),m in sp.intervals(p,eps=sp.Rational(1,10**9)):
        assert m==1
        if root_sign(A,a,b) and root_sign(B,a,b):
            roots.append((a,b))
    assert len(roots) == 1+(i==16)
    return roots


if __name__ == '__main__':
    lines = sys.stdin.read().splitlines()
    assert len(lines)==20
    for i,w in enumerate(lines):
        g,B = graph(w)
        V,F = construct(g,seeds[i])
        roots = check(i,V,F)
        print(i,'roots',len(roots or []),flush=True)
