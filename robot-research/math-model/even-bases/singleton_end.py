"""057zzba. Exact projective checks on the final three partial lists."""
from math import prod
import sys
import sympy as sp
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
from binary_pair import graph


R, a, b, c = ring('a,b,c', ZZ)
z, e = R.zero, R.one
x, y = sp.symbols('x y')


def cross(v, w):
    p = [v[i-2]*w[i-1]-v[i-1]*w[i-2] for i in range(3)]
    d = p[0].gcd(p[1]).gcd(p[2])
    assert d
    return [t.exquo(d) for t in p]


def dot(v, w):
    return sum(u*t for u, t in zip(v, w))


def construct(g, start):
    i, j, k, p, q = start[:5]
    assert len(set(start)) == len(start)
    assert i in g[j] and {i, j} <= g[k] and p in g[j] and q in g[k]
    V = {i: [e,z,z], j: [z,e,z], k: [z,z,e], p: [e,z,a], q: [e,b,z]}
    if len(start) == 6:
        assert start[5] in g[p]
        V[start[5]] = [-a,c,e]
    cost = {t: int(s>=3) for s, t in enumerate(start)}
    residual = {}
    while len(V) < len(g):
        options = []
        for t, u in enumerate(g):
            if t not in V and len(u & V.keys()) >= 2:
                h = sorted((cost[r],r) for r in u & V.keys())
                options.append((h[0][0]+h[1][0],t,[r for _,r in h]))
        d, t, (u, v, *extra) = min(options)
        V[t] = cross(V[u],V[v])
        cost[t] = d
        for w in extra:
            residual[t,w] = dot(V[t],V[w])
    return residual


def squares(f):
    # Discard only nonvanishing factors and repeated copies.
    unit, factors = f.factor_list()
    assert unit and unit*prod(t**k for t, k in factors) == f
    h = e
    for p, _ in factors:
        assert p.degree(c) <= 0
        parity = {(i%2,j%2) for i,j,_ in p}
        if len(parity) != 1 or min(p.values()) < 0 < max(p.values()):
            h *= p
    assert all(i%2 == j%2 == k == 0 for i,j,k in h)
    return sum(u*x**(i//2)*y**(j//2) for (i,j,_),u in h.items())


def check(g, start):
    r = construct(g, start)
    if len(start) == 6:
        # The third slope is uniquely determined by the edge (24,15).
        f = r[24,15]
        assert f.degree(c) == 1
        s, t = f.evaluate(c,0).set_ring(R), -f.diff(c)
        assert t == a**4*b**4 + a**2*b**4 + b**4 + b**2
        F = []
        for h in (r[15,7], r[3,7]):
            q = sum(d*a**i*b**j*s**k*t**(h.degree(c)-k)
                    for (i,j,k),d in h.items())
            F.append(squares(q))
        v = sp.factor(sp.resultant(*F,y))
        assert v == 16*x**37*(x+1)**9*(2*x-1)*(2*x+1)**22*(x**2-x+1)**2 * \
                    (x**2+x+1)**5*(3*x**2+3*x+1)**2
        u = sp.Poly(F[0].subs(x,sp.Rational(1,2)),y)
        assert u and min(u.coeffs()) > 0
        return v
    if start[0] == 1:
        h = sp.factor(sp.resultant(squares(r[16,19]),squares(r[20,16]),y))
        assert h == -2*x**13*(x+1)**8*(x**4+8*x**3+14*x**2+10*x+1) * \
                    (5*x**4+69*x**3+94*x**2+22*x+1)
        return h
    F = [squares(r[p]) for p in [(6,14), (3,2), (9,4), (1,8)]]
    h = sp.factor(sp.gcd_list([sp.resultant(F[0],p,y) for p in F[1:]]))
    assert h == x**2*(x+1)**18
    return h


if __name__ == '__main__':
    seeds = [[1,2,3,4,6], [22,20,23,18,11], [18,10,17,9,12,13]]
    lines = sys.stdin.read().splitlines()
    assert len(lines) == len(seeds)
    for line, seed in zip(lines,seeds):
        g, B = graph(line)
        assert len(g) == 26 and len(B) == 17
        print(seed, check(g,seed))
