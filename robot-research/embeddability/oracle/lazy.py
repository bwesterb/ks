#!/usr/bin/env python3
"""Lazy (counterexample-guided) exact unembeddability proofs.

Parametrisation as in embed.py (triangle = standard basis, cross products,
one-parameter families for vertices with a single known neighbour), but
 * vectors are primitive integer polynomial vectors (content divided out);
 * z3 only ever sees a small subsystem: a few orthogonality equations and a
   few "these two vertices are not parallel" conditions, chosen by looking at
   the model z3 returns (numerically) and adding a violated condition with
   the smallest support.
When the subsystem is unsatisfiable, the vertices/edges that define the
conditions used form a small subgraph, which is returned as the obstruction
candidate.  Every condition given to z3 is a necessary condition for an
embedding of that subgraph, but callers should still confirm the subgraph
with embed.check (independent encoding).

find(n, edges, timeout) -> ('unsat', (n', edges'), info) | ('sat?', None, info) | ('unknown', None, info)
"""
import itertools, os, sys, time
from fractions import Fraction
import sympy
from sympy import ZZ
import z3
from embed import parse, plan, fmt

NG = 6
R = sympy.ring(['x%d' % i for i in range(NG)], ZZ)[0]
G = R.gens
ONE, ZERO = R.one, R.zero

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def prim(v):
    g = ZERO
    for c in v: g = g.gcd(c) if g != ZERO else c
    if g == ZERO: return g, v
    return g, tuple(c.exquo(g) for c in v)
def factors(f):
    return [g for g, e in f.factor_list()[1]]

def toz3(f, X):
    s = []
    for mon, co in f.terms():
        t = z3.RealVal(int(co))
        for i, e in enumerate(mon):
            if e: t = t * X[i] ** e
        s.append(t)
    return z3.Sum(s) if s else z3.RealVal(0)

def evalf(f, pt):
    """value and sum of |terms| at the rational point pt (exact Fractions)"""
    v = Fraction(0); a = Fraction(0)
    for mon, co in f.terms():
        t = Fraction(int(co))
        for i, e in enumerate(mon):
            if e: t *= pt[i] ** e
        v += t; a += abs(t)
    return v, a

def small(f, pt, eps=Fraction(1, 10**25)):
    v, a = evalf(f, pt)
    return abs(v) <= eps * a

def relabel(vs, es):
    idx = {v: i for i, v in enumerate(vs)}
    return len(vs), sorted((idx[a], idx[b]) for a, b in es)

class Sys:
    pass

def myplan(n, adj, base, forced):
    """like embed.plan, but when no vertex has two assigned neighbours the next vertex of
    `forced` (which must have an assigned neighbour) gets the one-parameter family"""
    done = list(base); dset = set(base); steps = []; forced = list(forced)
    todo = set(range(n)) - dset
    while todo:
        best = None
        for v in sorted(todo):
            if len(adj[v] & dset) >= 2: best = v; break
        if best is not None:
            steps.append((best, 'cross', [u for u in done if u in adj[best]]))
        else:
            while forced and (forced[0] in dset or not (adj[forced[0]] & dset)): forced.pop(0)
            if forced: best = forced.pop(0)
            else:
                cands = [v for v in todo if adj[v] & dset]
                if not cands: return None
                best = max(cands, key=lambda v: (sum(1 for w in adj[v] & todo if adj[w] & dset), len(adj[v] & todo)))
            steps.append((best, 'perp', [next(u for u in done if u in adj[best])]))
        done.append(best); dset.add(best); todo.discard(best)
    return steps

def build(n, edges, base=None, forced=None):
    adj = [set() for _ in range(n)]
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    if base is None:
        bases = [(a, b, c) for a, b in edges for c in adj[a] & adj[b] if c > b]
        if not bases: return None
        base = min(bases, key=lambda b: plan(n, adj, b)[1])
    if forced is None: steps, _ = plan(n, adj, base)
    else:
        steps = myplan(n, adj, base, forced)
        if steps is None: return None
    E = ((ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE))
    S = Sys(); S.n = n; S.base = base
    vec = {v: E[i] for i, v in enumerate(base)}
    sup = {v: frozenset(base) for v in base}          # vertices needed to define v
    dedges = {v: frozenset() for v in base}           # edges needed to define v
    tri = frozenset([(min(a, b), max(a, b)) for a, b in itertools.combinations(base, 2)])
    par = {}; pperp = {}
    cnt = 0; eqs = []; nz0 = []; hom = []
    for v, kind, ps in steps:
        e2 = lambda a: (min(a, v), max(a, v))
        if kind == 'cross':
            a, b = ps[0], ps[1]
            c, w = prim(cross(vec[a], vec[b]))
            if c == ZERO:   # identically parallel parents
                S.trivial = (sup[a] | sup[b], dedges[a] | dedges[b]); S.tri = tri; return S
            vec[v] = w; par[v] = (a, b)
            sup[v] = sup[a] | sup[b] | {v}; dedges[v] = dedges[a] | dedges[b] | {e2(a), e2(b)}
            for u in ps[2:]:
                eqs.append((v, u))
        elif kind == 'perp':
            u = ps[0]
            if cnt + 2 > NG: return None
            sup[v] = sup[u] | {v}; dedges[v] = dedges[u] | {e2(u)}
            if u in base:
                a = E[1] if u == base[0] else E[0]
                w1 = cross(vec[u], a); w2 = cross(vec[u], w1)
                q = G[cnt]; cnt += 1; nz0.append(q)
                vec[v] = prim(tuple(w1[i] + q*w2[i] for i in range(3)))[1]
            elif u in par:
                # u = a x b, so v is in span(a, b) and parallel to neither
                a, b = par[u]
                q = G[cnt]; cnt += 1; nz0.append(q)
                vec[v] = prim(tuple(vec[a][i] + q*vec[b][i] for i in range(3)))[1]
            elif u in pperp:
                # u itself has a single defining neighbour u0; v and u0 are both orthogonal to u and
                # not parallel, so v = t u0 + (u0 x u) for some t (any real t)
                u0 = pperp[u]
                q = G[cnt]; cnt += 1
                w = cross(vec[u0], vec[u])
                vec[v] = prim(tuple(q*vec[u0][i] + w[i] for i in range(3)))[1]
            else:
                a = E[0]
                w1 = cross(vec[u], a); w2 = cross(vec[u], w1)
                p, q = G[cnt], G[cnt+1]; cnt += 2
                hom.append((p, q))
                vec[v] = tuple(p*w1[i] + q*w2[i] for i in range(3))
            pperp[v] = u
        else:
            return None
    S.vec, S.sup, S.dedges, S.tri, S.cnt, S.eqs, S.nz0, S.hom = vec, sup, dedges, tri, cnt, eqs, nz0, hom
    S.trivial = None
    return S

TCALL = float(os.environ.get('LAZY_TCALL', '0.5'))

def find(n, edges, timeout=20, maxiter=200, base=None, verbose=False, tcall=None, forced=None):
    if tcall is None: tcall = TCALL
    t0 = time.time()
    S = build(n, edges, base, forced)
    if S is None: return 'unknown', None, 'noplan'
    def graph(vs, es):
        return sorted(vs), sorted(es)
    if S.trivial:
        return 'unsat', graph(S.trivial[0], S.trivial[1] | S.tri), 'trivial'
    vec, sup = S.vec, S.sup
    X = [z3.Real('x%d' % i) for i in range(NG)]
    # equation polynomials, cheapest support first
    eqp = []
    for (v, u) in S.eqs:
        f = dot(vec[v], vec[u])
        eqp.append((len(sup[v] | sup[u]), (v, u), f))
    eqp.sort(key=lambda x: x[0])
    for sz, (v, u), f in eqp:
        if f != ZERO and f.is_ground:      # non-zero constant: contradiction without parameters
            return 'unsat', graph(sup[v] | sup[u], S.dedges[v] | S.dedges[u] | S.tri | {(min(u, v), max(u, v))}), 'const'
    cons = []      # (z3 formula, vertex set, edge set)
    for q in S.nz0: cons.append((X[G.index(q)] != 0, frozenset(), frozenset()))
    for p, q in S.hom: cons.append((z3.Or(X[G.index(p)] != 0, X[G.index(q)] != 0), frozenset(), frozenset()))
    usedeq = set(); usedpair = set(); ncons0 = len(cons)
    tz = 0; it = 0; pt = None; nbad = 0
    pairs = sorted(itertools.combinations(range(n), 2), key=lambda p: len(sup[p[0]] | sup[p[1]]))
    while it < maxiter and time.time() - t0 < timeout:
        it += 1
        s = z3.Solver(); s.set('timeout', int(max(0.05, min(tcall, timeout - (time.time() - t0))) * 1000))
        for c in cons: s.add(c[0])
        t1 = time.time(); r = s.check(); tz += time.time() - t1
        if r == z3.unsat:
            vs = set(S.base); es = set(S.tri)
            for _, v, e in cons: vs |= v; es |= e
            return 'unsat', graph(vs, es), 'iter=%d eq=%d pairs=%d bad=%d z3=%.1f tot=%.1f' % (it, len(usedeq), len(usedpair), nbad, tz, time.time() - t0)
        if r != z3.sat:
            # z3 gave up on this subsystem: withdraw the condition added last (it stays marked as
            # used, so it is not chosen again) and pick another one violated by the previous model
            if pt is None or len(cons) <= ncons0:
                return 'unknown', None, 'z3 unknown iter=%d eq=%d pairs=%d' % (it, len(usedeq), len(usedpair))
            cons.pop(); nbad += 1
        else:
            m = s.model(); pt = []
            for i in range(NG):
                val = m.eval(X[i], model_completion=True)
                if z3.is_algebraic_value(val): val = val.approx(60)
                pt.append(val.as_fraction())
        # violated condition with the smallest support
        best = None
        for sz, (v, u), f in eqp:
            if (v, u) in usedeq: continue
            if f != ZERO and not small(f, pt):
                best = (sz, 'eq', (v, u), f); break
        for a, b in pairs:
            sz = len(sup[a] | sup[b])
            if best and sz >= best[0]: break
            if (a, b) in usedpair: continue
            c = cross(vec[a], vec[b])
            if all(small(x, pt) for x in c):
                best = (sz, 'pair', (a, b), c); break
        if best is None:
            if nbad: return 'unknown', None, 'z3 unknown bad=%d iter=%d' % (nbad, it)
            return 'sat?', None, 'model %s' % pt
        if verbose: print('  add', best[1], best[2], 'support', best[0], file=sys.stderr)
        if best[1] == 'eq':
            v, u = best[2]; usedeq.add((v, u))
            fs = factors(best[3])
            cons.append((z3.Or([toz3(g, X) == 0 for g in fs]), sup[v] | sup[u], S.dedges[v] | S.dedges[u] | {(min(u, v), max(u, v))}))
        else:
            a, b = best[2]; usedpair.add((a, b))
            c, w = prim(best[3])
            fl = [toz3(g, X) != 0 for g in factors(c)] if not c.is_ground else []
            if not any(x.is_ground and x != ZERO for x in w):
                fl.append(z3.Or([toz3(x, X) != 0 for x in w if x != ZERO]))
            cons.append((z3.And(fl) if fl else z3.BoolVal(True), sup[a] | sup[b], S.dedges[a] | S.dedges[b]))
    return 'unknown', None, 'limit iter=%d eq=%d pairs=%d bad=%d' % (it, len(usedeq), len(usedpair), nbad)

if __name__ == '__main__':
    for line in sys.stdin:
        if not line.strip(): continue
        n, edges = parse(line)
        t = time.time(); r, g, info = find(n, edges, 60, verbose='-v' in sys.argv)
        print(r, '%.1f' % (time.time() - t), info, fmt(*relabel(*g)) if g else '', flush=True)
