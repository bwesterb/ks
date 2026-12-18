#!/usr/bin/env python3
"""Faster exact embeddability test: same parametrisation as embed.py, but the
vectors are kept as primitive integer polynomial vectors (content removed),
orthogonality equations are factored, factors that must be non-zero (contents
of cross products of distinct vertices) are divided out, and only the reduced
system goes to z3.   Usage like embed.py (-m, -t, -j)."""
import itertools, multiprocessing, sys, time
import sympy
from sympy import ZZ
import z3
import embed
from embed import parse, plan, fmt, induced

NG = 8
R = sympy.ring(['x%d' % i for i in range(NG)], ZZ)[0]
G = R.gens
ONE, ZERO = R.one, R.zero

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def content(v):
    g = ZERO
    for c in v: g = g.gcd(c) if g != ZERO else c
    return g
def prim(v):
    g = content(v)
    if g == ZERO: return g, v
    return g, tuple(c.exquo(g) for c in v)
def factors(f):
    """distinct irreducible non-constant factors"""
    return [g for g, e in f.factor_list()[1]]
def isconst(f): return f.is_ground

class Unsat(Exception): pass

def system(n, edges):
    """Returns (nparams, eqs, nz, nzvec) or raises Unsat; None if a 'free' step is needed.
    eqs: list of lists of irreducible polys (one of them must vanish)
    nz: set of irreducible polys that must be non-zero
    nzvec: list of triples, not all zero"""
    adj = [set() for _ in range(n)]
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    bases = [(a, b, c) for a, b in edges for c in adj[a] & adj[b] if c > b]
    if not bases: return None
    best = min(bases, key=lambda b: plan(n, adj, b)[1])
    steps, _ = plan(n, adj, best)
    E = ((ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE))
    vec = {v: E[i] for i, v in enumerate(best)}
    cnt = 0; eqs = []; nz = set(); nzvec = []; inbase = set(best)
    for v, kind, ps in steps:
        if kind == 'cross':
            c, w = prim(cross(vec[ps[0]], vec[ps[1]]))
            if c == ZERO: raise Unsat()        # parents identically parallel
            vec[v] = w
            for u in ps[2:]: eqs.append(dot(w, vec[u]))
        elif kind == 'perp':
            u = ps[0]
            a = E[1] if u == best[0] else E[0]
            w1 = cross(vec[u], a); w2 = cross(vec[u], w1)
            if cnt + 2 > NG: return None
            if u in inbase:
                q = G[cnt]; cnt += 1; nz.add(q)
                vec[v] = prim(tuple(w1[i] + q*w2[i] for i in range(3)))[1]
            else:
                p, q = G[cnt], G[cnt+1]; cnt += 2
                nzvec.append((p, q, ZERO))
                vec[v] = tuple(p*w1[i] + q*w2[i] for i in range(3))   # content kept (p,q homogeneous)
        else:
            return None
    for a, b in itertools.combinations(range(n), 2):
        c, w = prim(cross(vec[a], vec[b]))
        if c == ZERO: raise Unsat()
        if not isconst(c): nz.update(factors(c))
        if not any(isconst(x) and x != ZERO for x in w): nzvec.append(w)
    # reduce equations
    req = []
    for f in eqs:
        if f == ZERO: continue
        fs = [g for g in factors(f) if g not in nz and -g not in nz]
        if not fs: raise Unsat()
        req.append(fs)
    # drop nzvec implied by nz
    nzvec = [w for w in nzvec if not any(x in nz or -x in nz for x in w)]
    return cnt, req, nz, nzvec

def toz3(f, X):
    s = z3.RealVal(0)
    for mon, co in f.terms():
        t = z3.RealVal(int(co))
        for i, e in enumerate(mon):
            for _ in range(e): t = t * X[i]
        s = s + t
    return s

def embeddable(n, edges, timeout=20):
    try:
        sy = system(n, edges)
    except Unsat:
        return 'unsat', 'poly'
    if sy is None:
        return embed.embeddable(n, edges, timeout)[0], 'embed'
    cnt, req, nz, nzvec = sy
    X = [z3.Real('x%d' % i) for i in range(NG)]
    s = z3.Solver(); s.set('timeout', timeout * 1000)
    for fs in req: s.add(z3.Or([toz3(g, X) == 0 for g in fs]))
    for g in nz: s.add(toz3(g, X) != 0)
    for w in nzvec: s.add(z3.Or([toz3(x, X) != 0 for x in w if x != ZERO]))
    r = s.check()
    return str(r), 'z3'

def _worker(q, n, edges, timeout):
    q.put(embeddable(n, edges, timeout))

def check(n, edges, timeout):
    q = multiprocessing.Queue()
    p = multiprocessing.Process(target=_worker, args=(q, n, edges, timeout))
    p.start(); p.join(timeout + 5)
    if p.is_alive():
        p.kill(); p.join(); return 'unknown', None
    return q.get()

if __name__ == '__main__':
    multiprocessing.set_start_method('fork')
    for line in sys.stdin:
        n, edges = parse(line)
        t = time.time(); r = check(n, edges, 30)
        print(r, '%.2f' % (time.time() - t), line.strip()[:30], flush=True)
