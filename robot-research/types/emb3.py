"""Exact embeddability as in embed.py, but the vectors are kept as sympy
polynomials in the parameters: common factors of a vector are divided out and
the orthogonality equations are factorised before they go to z3."""
import itertools, functools, sys, time
import sympy, z3
import embed
def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def norm(v):
    v = [sympy.expand(c) for c in v]
    g = functools.reduce(sympy.gcd, v)
    if g != 0 and g != 1: v = [sympy.cancel(c / g) for c in v]
    return tuple(sympy.expand(c) for c in v)
def toz3(e, zv):
    e = sympy.expand(e)
    if e.is_number: return z3.RealVal(str(sympy.Rational(e)))
    syms = sorted(e.free_symbols, key=str)
    P = sympy.Poly(e, *syms)
    tot = None
    for mon, coef in P.terms():
        t = z3.RealVal(str(sympy.Rational(coef)))
        for s, k in zip(syms, mon):
            for _ in range(k): t = t * zv[s]
        tot = t if tot is None else tot + t
    return tot
def setup(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    bases = [(a, b, c) for a, b in edges for c in adj[a] & adj[b] if c > b]
    if not bases: bases = edges
    best = min(bases, key=lambda b: embed.plan(n, adj, b)[1])
    steps, _ = embed.plan(n, adj, best)
    E = [(sympy.Integer(1), sympy.Integer(0), sympy.Integer(0)), (sympy.Integer(0), sympy.Integer(1), sympy.Integer(0)), (sympy.Integer(0), sympy.Integer(0), sympy.Integer(1))]
    vec = {}; eqs = []; side = []   # side: list of ('or', [syms]) / ('ne', sym)
    for i, v in enumerate(best): vec[v] = E[i]
    cnt = 0; inbase = set(best); params = []
    for v, kind, ps in steps:
        if kind == 'cross':
            vec[v] = norm(cross(vec[ps[0]], vec[ps[1]]))
            for u in ps[2:]: eqs.append(sympy.expand(dot(vec[v], vec[u])))
        elif kind == 'perp':
            u = ps[0]
            a = E[1] if u == best[0] else E[0]
            w1 = cross(vec[u], a); w2 = cross(vec[u], w1)
            if len(best) == 3 and u in inbase:
                q = sympy.Symbol('t%d' % cnt); cnt += 1; params.append(q)
                side.append(('ne', q)); p = 1
            else:
                p, q = sympy.Symbol('s%d' % cnt), sympy.Symbol('t%d' % cnt); cnt += 1; params += [p, q]
                side.append(('or', [p, q]))
            vec[v] = norm([p * w1[i] + q * w2[i] for i in range(3)])
        else:
            vec[v] = tuple(sympy.Symbol('f%d_%d' % (v, i)) for i in range(3)); params += list(vec[v])
    return vec, eqs, side, params
def embeddable(n, edges, timeout=60):
    """case split on the homogeneous parameter pairs: s = 1, or s = 0 and t = 1"""
    if not edges: return 'sat', None
    vec0, eqs0, side, params = setup(n, edges)
    ors = [x for k, x in side if k == 'or']
    t_end = time.time() + timeout
    unknown = False
    for case in itertools.product((0, 1), repeat=len(ors)):
        sub = {}
        for c, (p, q) in zip(case, ors):
            if c == 0: sub[p] = 1
            else: sub[p] = 0; sub[q] = 1
        vec = {v: norm([c.subs(sub) for c in vec0[v]]) for v in vec0}
        eqs = [sympy.expand(e.subs(sub)) for e in eqs0]
        left = t_end - time.time()
        if left <= 0: return 'unknown', None
        r = solve1(n, vec, eqs, side, [p for p in params if p not in sub], left)
        if r[0] == 'sat': return r
        if r[0] != 'unsat': unknown = True
    return ('unknown' if unknown else 'unsat'), None
def solve1(n, vec, eqs, side, params, timeout):
    zv = {p: z3.Real(str(p)) for p in params}
    s = z3.Solver(); s.set('timeout', int(timeout * 1000))
    for k, x in side:
        if k == 'ne': s.add(zv[x] != 0)
    for e in eqs:
        if e == 0: continue
        if e.is_number: return 'unsat', None
        _, fl = sympy.factor_list(e)
        s.add(z3.Or([toz3(f, zv) == 0 for f, _ in fl]))
    for a, b in itertools.combinations(range(n), 2):
        c = [sympy.expand(x) for x in cross(vec[a], vec[b])]
        if all(x == 0 for x in c): return 'unsat', None
        nz = [x for x in c if x != 0]
        if any(x.is_number for x in nz): continue
        s.add(z3.Or([toz3(x, zv) != 0 for x in nz]))
    r = s.check()
    if r == z3.sat:
        m = s.model()
        return 'sat', [[m.eval(toz3(c, zv), model_completion=True) for c in vec[v]] for v in range(n)]
    return str(r), None
if __name__ == '__main__':
    for l in sys.stdin:
        n, e = embed.parse(l)
        t = time.time(); r = embeddable(n, e, int(sys.argv[1]) if len(sys.argv) > 1 else 20)
        print(l.split()[-1] if not l[0].isdigit() else 'edgelist', r[0], '%.1fs' % (time.time() - t), str(r[1])[:300] if r[1] else ''); sys.stdout.flush()
