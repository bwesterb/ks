#!/usr/bin/env python3
"""Independent algebraic encoding of R^3-embeddability (agentG).

build(n, edges, base, forced) -> system:
  triangle base -> e1,e2,e3; a vertex with >=2 assigned neighbours is the primitive part of the
  cross product of the first two (further neighbours give equations); otherwise a vertex v with
  one assigned neighbour u gets ONE parameter q:
     u in base              : v = w1 + q*w2, w1,w2 the other two base vectors
                              (v is not parallel to w1, hence has a nonzero w1-component; scale)
     u = prim(a x b)        : v = a + q*b     (v in span(a,b), v not parallel to b)
     u = perp of parent u0  : v = q*u0 + (u0 x u)   (v perp u, v not parallel to u0)
  All three are without loss of generality for embeddings (pairwise non-parallel vectors).
Conditions:
  eqs : polynomials that must vanish (dot products of extra edges)
  nz  : polynomials that must be non-zero at every REAL embedding point:
        for each pair a<b: cross(vec a, vec b) = c*w (c content); c != 0 and |w|^2 != 0.
"""
import itertools, sys
import sympy
from sympy import ZZ

NG = 5
R = sympy.ring(['x%d' % i for i in range(NG)], ZZ)[0]
G = R.gens
ONE, ZERO = R.one, R.zero


def parse(line):
    w = line.split()
    if len(w) >= 3 and w[0].isdigit():
        return int(w[0]), [tuple(map(int, e.split('-'))) for e in w[2:]]
    s = w[-1]
    n = ord(s[0]) - 63
    bits = []
    for c in s[1:]:
        x = ord(c) - 63
        bits += [(x >> i) & 1 for i in range(5, -1, -1)]
    edges, k = [], 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                edges.append((i, j))
            k += 1
    return n, edges


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]


def prim(v):
    g = ZERO
    for c in v:
        g = g.gcd(c) if g != ZERO else c
    if g == ZERO:
        return g, v
    return g, tuple(c.exquo(g) for c in v)


def norm(f):
    """primitive, sign-normalised"""
    if f == ZERO:
        return f
    f = f.primitive()[1]
    if f.LC < 0:
        f = -f
    return f


def factors(f):
    return [norm(g) for g, e in f.factor_list()[1]]


def adjlist(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)
    return adj


def triangles(n, edges):
    adj = adjlist(n, edges)
    return [(a, b, c) for a, b in edges for c in adj[a] & adj[b] if c > b]


def plan(n, adj, base, forced=()):
    """steps (v, kind, parents); kind in cross/perp.  None if graph not connected from base."""
    done = list(base); dset = set(base); steps = []; forced = list(forced)
    todo = set(range(n)) - dset
    npar = 0
    while todo:
        best = None
        for v in sorted(todo):
            if len(adj[v] & dset) >= 2:
                best = v; break
        if best is not None:
            steps.append((best, 'cross', [u for u in done if u in adj[best]]))
        else:
            while forced and (forced[0] in dset or not (adj[forced[0]] & dset)):
                forced.pop(0)
            if forced:
                best = forced.pop(0)
            else:
                cands = [v for v in todo if adj[v] & dset]
                if not cands:
                    return None, None
                best = max(cands, key=lambda v: (sum(1 for w in adj[v] & todo if adj[w] & dset),
                                                 len(adj[v] & todo), -v))
            steps.append((best, 'perp', [next(u for u in done if u in adj[best])]))
            npar += 1
        done.append(best); dset.add(best); todo.discard(best)
    return steps, npar


class Sys:
    pass


def build(n, edges, base, forced=(), light=False):
    adj = adjlist(n, edges)
    steps, npar = plan(n, adj, base, forced)
    if steps is None or npar > NG:
        return None
    E = ((ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE))
    S = Sys(); S.n = n; S.edges = edges; S.base = base; S.steps = steps; S.npar = npar
    vec = {v: E[i] for i, v in enumerate(base)}
    par = {}; pperp = {}
    cnt = 0; eqs = []; S.trivial = None; S.pv = []
    for v, kind, ps in steps:
        if kind == 'cross':
            a, b = ps[0], ps[1]
            c, w = prim(cross(vec[a], vec[b]))
            if c == ZERO:
                S.trivial = (a, b); return S
            vec[v] = w; par[v] = (a, b)
            for u in ps[2:]:
                eqs.append(((v, u), dot(w, vec[u])))
        else:
            u = ps[0]
            q = G[cnt]; cnt += 1; S.pv.append(v)
            if u in base:
                o = [x for x in base if x != u]
                vec[v] = tuple(vec[o[0]][i] + q*vec[o[1]][i] for i in range(3))
            elif u in par:
                a, b = par[u]
                vec[v] = prim(tuple(vec[a][i] + q*vec[b][i] for i in range(3)))[1]
            else:
                u0 = pperp[u]
                w = cross(vec[u0], vec[u])
                vec[v] = prim(tuple(q*vec[u0][i] + w[i] for i in range(3)))[1]
            pperp[v] = u
    S.vec = vec
    if light:
        S.eqs = [(e, f) for e, f in eqs if f != ZERO]
        return S
    # non-degeneracy: for each pair cross = c*w; c != 0 (nzc) and w != 0 as a vector (nzv)
    nzc = {}; nzv = {}
    for a, b in itertools.combinations(range(n), 2):
        c, w = prim(cross(vec[a], vec[b]))
        if c == ZERO:
            S.trivial = (a, b); return S
        if not c.is_ground:
            nzc.setdefault(norm(c), (a, b))
        if any(x.is_ground and x != ZERO for x in w):
            continue
        if w[next(i for i in range(3) if w[i] != ZERO)].LC < 0:
            w = tuple(-x for x in w)
        nzv.setdefault(w, (a, b))
    S.nzc, S.nzv = nzc, nzv
    S.eqs = [(e, f) for e, f in eqs if f != ZERO]
    S.const = None
    for e, f in S.eqs:
        if f.is_ground:
            S.const = e
    return S


def best_bases(n, edges, k=5):
    """triangles ordered by (number of parameters, total number of terms of the equations)"""
    adj = adjlist(n, edges)
    bs = []
    for b in triangles(n, edges):
        st, npar = plan(n, adj, b)
        if st is not None:
            bs.append((npar, b))
    if not bs:
        return []
    m = min(x[0] for x in bs)
    sc = []
    for npar, b in bs:
        if npar > m + 1 or npar > NG:
            continue
        S = build(n, edges, b, light=True)
        if S.trivial:
            return [(npar, b)]
        sc.append((npar - m, sum(len(f) for e, f in S.eqs), npar, b))
    sc.sort(key=lambda x: (x[1] * (1 + 3 * x[0]), x[3]))
    return [(x[2], x[3]) for x in sc[:k]]


def sing_poly(f):
    return str(f.as_expr()).replace('**', '^')


