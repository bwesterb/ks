"""073e. Exact endpoints and optional comparison with the C++ enumeration."""
from itertools import combinations, product
from pathlib import Path
import sys

import sympy as sp
from sympy.polys.rings import ring

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "valuations"))
from path_polynomials import dot, norm, starts


def rows(lines):
    for line in lines:
        if not line.strip():
            continue
        w, *masks = line.split()
        assert len(w) == len(masks)
        g = [{i for i in range(len(w)) if int(m) >> i & 1} for m in masks]
        assert all(i not in a and all(i in g[j] for j in a)
                   for i, a in enumerate(g))
        yield tuple(map(int, w)), g


def isos(A, B):
    n = len(A)
    if n != len(B):
        return
    T = [list(map(len, A)), list(map(len, B))]
    while True:
        C = [[(u[i], tuple(sorted(u[j] for j in b))) for i, b in enumerate(G)]
             for G, u in zip((A, B), T)]
        if sorted(C[0]) != sorted(C[1]):
            return
        s = sorted(set(C[0]))
        if len(s) == len(set(T[0])):
            break
        T = [[s.index(x) for x in r] for r in C]
    P = {}

    def extend():
        if len(P) == n:
            yield tuple(P[i] for i in range(n))
            return
        i = min((i for i in range(n) if i not in P),
                key=lambda i: (-len(A[i] & P.keys()), T[0].count(T[0][i])))
        for j in range(n):
            if j in P.values() or T[0][i] != T[1][j]:
                continue
            if all((k in A[i]) == (v in B[j]) for k, v in P.items()):
                P[i] = j
                yield from extend()
                del P[i]

    yield from extend()


def triples(A):
    return [(i, j, k) for i, j, k in combinations(range(len(A)), 3)
            if j in A[i] and k in A[i] & A[j]]


def check_alpha(w, A):
    # A witness for weight 6 and the number of maximum independent sets.
    def visit(left, weight, chosen):
        assert weight <= 6
        if weight == 6:
            yield chosen
            return
        while left:
            v = left.pop()
            yield from visit(left - A[v], weight + w[v], chosen | {v})

    choices = list(visit(set(range(len(A))), 0, set()))
    assert choices
    return choices


def check_slots(w, A):
    B = triples(A)
    U = {i for i in range(len(A)) if all(i not in b for b in B)}
    assert len(B) == 5 and len(U) == 4 and all(not (A[i] & U) for i in U)
    assert all(w[i] == max(1, sum(i in b for b in B)) for i in range(len(A)))
    C = check_alpha(w, A)
    assert any(
        all(i not in A[j] for i, j in combinations(S, 2))
        for S in product(*B))
    assert set.union(*C) == set(range(len(w)))

    # Neighbours of an additional ray have disjoint neighbourhoods
    # inside the old support. Try every such set.
    def check_extra(start, blocked, seen):
        assert any(not (S & blocked) for S in C)
        for i in range(start, len(w)):
            if not (A[i] & seen):
                check_extra(i+1, blocked | {i}, seen | A[i])

    check_extra(0, set(), set())
    print("exception", len(A), "independent sixes", len(C), "bases", B,
          "uncovered", sorted(U))


def small():
    # Templates of 073d section 2. First three axes, next six faces,
    # four bodies, three additional directions.
    v = [(1, 0, 0), (0, 1, 0), (0, 0, 1),
         (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1),
         (1, 1, 0), (1, -1, 0),
         (1, 1, -1), (-1, 1, 1), (1, -1, 1), (1, 1, 1)]
    for n in (13, 16):
        for omit in ((True,) if n == 13 else (True, False)):
            A = [set() for _ in range(n)]
            for i, j in combinations(range(n), 2):
                edge = (sum(a*b for a, b in zip(v[i], v[j])) == 0
                        if j < 13 else i >= 13 or j == i + 4)
                if edge and not (omit and (i, j) == (3, 4)):
                    A[i].add(j)
                    A[j].add(i)
            yield A, omit

R, z, x, y = ring("z,x,y", sp.ZZ)
X, Y, Z, T = sp.symbols("x y z t")
SEEDS = [(5, 0, 14, 2), (14, 6, 15, 3), (3, 14, 8, 18),
         (0, 8, 10, 1), (5, 10, 13, 1), (6, 11, 14, 16)]


def steps(A, seed, path):
    if path:
        return next(t for s, t in starts(A, 2) if s == seed)
    # Choose the next cross product with small polynomial coordinates.
    known = set(seed)
    P = initial(seed, False)
    out = []

    def degree(i):
        return sum(max((sum(m) for m in u), default=0) for u in P[i])

    while len(P) < len(A):
        candidates = []
        for i, adj in enumerate(A):
            nbr = sorted(known & adj, key=lambda j: (degree(j), j))
            if i not in known and len(nbr) >= 2:
                candidates.append((degree(nbr[0]) + degree(nbr[1]),
                                   -len(nbr), i, nbr))
        _, _, v, (a, b, *others) = min(candidates)
        out.append((v, a, b, others))
        P[v] = norm(P[a], P[b], x, y)
        known.add(v)
    return out


def initial(seed, path):
    a, b, c, d = seed
    O, I = R.zero, R.one
    return {a: (I, O, O), b: (O, I, O), c: (O, I, I),
            d: (I, O, I) if path else (I, I, z)}


def factors(p):
    def definite(f):
        return (all(m[0] % 2 == 0 for m in f)
                and any(m[0] == 0 for m in f)
                and len({sp.sign(t) for t in f.values()}) == 1)

    return sp.prod(f.as_expr() for f, k in p.factor_list()[1] if not definite(f))


def construct(i, A):
    path = i in (2, 5)
    seed = SEEDS[i]
    edges = [(j, k) for j, k in combinations(range(4), 2)
             if seed[j] in A[seed[k]]]
    assert edges == [(0, 1), (0, 2)] + ([(1, 3)] if path else [])
    P = initial(seed, path)
    E = []
    for v, a, b, extra in steps(A, seed, path):
        assert A[v] & P.keys() == {a, b, *extra}
        P[v] = norm(P[a], P[b], x, y)
        assert P[v]
        for j in extra:
            p = dot(P[v], P[j], x, y)
            if p:
                E.append(factors(p))
    assert len(P) == 19
    scale = X*Y if path else X*Y*(Y+Z)
    args = (T, X, Y) if path else (T, X, Y, Z)
    basis = sp.groebner(E + [T*scale - 1], *args, domain=sp.QQ)
    F = [v for v in basis if not v.has(T)]
    print("case", i, [sp.factor(v) for v in F])
    if path:
        assert F == [X-Y**2, ((Y-1)**4*(Y+1)**2).expand()]
        return P, sp.S.One, sp.S.One, Z
    fx, fy, fz = F
    xx = sp.solve(fx, X)[0]
    yy = sp.solve(fy, Y)[0]
    assert sp.expand(fx - X + xx) == sp.expand(fy - Y + yy) == 0
    assert (xx.free_symbols | yy.free_symbols) <= {Z} and fz.free_symbols == {Z}
    if i == 1:
        assert xx.subs(Z, 0) < 0 and fz.subs(Z, 0) == 0
        fz = sp.quo(fz, Z, Z)
    if i == 3:
        assert fz == ((Z-1)**4).expand()
        fz = Z-1
    return P, xx, yy, fz



def explicit(y, z, one=sp.S.One):
    # Positive x = y*(y+1), diagonal metric (x,y,1).
    h = y + 1
    return [
        (0, 0, one), (one, one, z), (y**2-z, -h*z, y*h*z),
        (one, -one, y), (one, 0, h), (one, 0, 0), (one, -h-z, y),
        (y**2+z, h*z, y*h*z), (one, h, 0), (one, one, -y),
        (0, one, 0), (one, -h+z, -y), (z, -z, -y**2), (0, one, one),
        (0, one, -one), (one, -one, -y), (-one, h, 0), (one, 0, -h),
        (one, one, y)
    ]


def finish(i, w, A):
    P, xx, yy, h = construct(i, A)

    def red(v):
        return sp.rem(v, h, Z, domain=sp.QQ)

    def val(p):
        return red(p.as_expr().subs({X: xx, Y: yy}))

    def parallel(u, v):
        return all(red(u[k-1]*v[k-2] - u[k-2]*v[k-1]) == 0 for k in range(3))

    def inner(u, v):
        return red(xx*u[0]*v[0] + yy*u[1]*v[1] + u[2]*v[2])

    V = [tuple(val(u) for u in P[j]) for j in range(len(P))]
    if i in (0, 1):
        a, b = (4, 6) if i == 0 else (4, 8)
        assert b not in A[a] and inner(V[a], V[b]) == 0
    elif i in (2, 3, 5):
        assert any(parallel(u, v) for u, v in combinations(V, 2))
    else:
        assert i == 4 and h == Z**6 - 6*Z**4 - 4
        assert xx == (Z**4-2*Z**2-8)/6 and yy == (-Z**4+8*Z**2-4)/6
        assert sp.Poly(h, Z, domain=sp.QQ).is_irreducible
        assert red(yy**3 - 2) == red(xx - yy*(1+yy)) == red(Z**2-(1+yy)**2-1) == 0
        for u, v in zip(V, explicit(yy, Z)):
            assert any(red(p) != 0 for p in v) and parallel(u, v)
        for a, b in combinations(range(19), 2):
            assert not parallel(V[a], V[b])
            assert (b in A[a]) == (inner(V[a], V[b]) == 0)
        f = (0, 1, 7, 15, 17, 5, 11, 2, 8, 18, 10, 6, 12, 14, 13, 3, 16, 4, 9)
        assert sorted(f) == list(range(19))
        for j, u in enumerate(V):
            v = tuple(a.subs(Z, -Z)*b for a, b in zip(u, (1, 1, -1)))
            assert parallel(v, V[f[j]])
        check_slots(w, A)


def compare(reps, stream):
    matches = [0]*len(reps)
    for w, A in rows(stream):
        m, = [j for j, (v, B) in enumerate(reps)
              if any(all(v[p[i]] == x for i, x in enumerate(w)) for p in isos(A, B))]
        matches[m] += 1
    print("counts", matches)
    assert matches == [2, 2, 1, 20, 10, 13, 6, 18, 8]


if __name__ == "__main__":
    reps = []
    for A, omit in small():
        w = (1, 2, 2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1) if len(A) == 13 else (2,)*3+(1,)*13
        reps.append((w, A))
        if not omit:
            check_slots(w, A)
    with (HERE / "nineteen.txt").open() as file:
        large = list(rows(file))
    assert len(large) == 6
    for i, (w, A) in enumerate(large):
        assert w == (1,)*19
        finish(i, w, A)
    if sys.argv[1:] == ["--compare"]:
        compare(reps + large, sys.stdin)
