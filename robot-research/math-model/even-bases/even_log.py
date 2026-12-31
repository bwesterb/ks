"""057zzau. Exact additive contradictions for the surviving twenty-base lists."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
import sys
from even_partitions import a, b, coordinates, cross, dot, edges, lists, read


def pair(i, j):
    return min(i, j), max(i, j)


def difference(x, y):
    row = Counter(x)
    row.subtract(y)
    return tuple(sorted((i, k) for i, k in row.items() if k))


def constraints(G, B, signs):
    """Terms are lists of factors, rows are sparse linear combinations of logs."""
    D = {(j, i): '-0+?'.index(signs[i*(i-1)//2+j])-1 for i in range(30)
         for j in range(i)}
    assert {e for e in D if not D[e]} == G
    Q, eq = {}, set()
    strict = {((i, 1),) for i in range(60)}

    def put(i, j, factors):
        k = pair(i, j)
        assert abs(D[k]) == 1
        relation = difference(factors, Q.setdefault(k, factors))
        if relation:
            eq.add(relation)

    N = [{j for j in range(30) if pair(i, j) in G} for i in range(30)]
    for x in range(30):
        u, v = [sorted(set(t)-{x}) for t in B if x in t]
        for i in (0, 1):
            for j in (0, 1):
                put(u[i], v[j], (2*x+(i^j),))
    for t in B:
        for x, y in combinations(t, 2):
            k, = set(t)-{x, y}
            for i in sorted(N[x]-set(t)):
                for j in sorted(N[y]-set(t)):
                    put(i, j, Q[pair(i, k)]+Q[pair(j, k)])
    for t in B:
        for i, j in combinations(sorted(set(range(30))-set(t)), 2):
            if D[i, j] and (i, j) not in Q:
                continue
            plus, minus = [], []
            if D[i, j]:
                (minus if D[i, j] == 1 else plus).append(Q[i, j])
            for k in t:
                u, v = pair(i, k), pair(j, k)
                if not D[u] or not D[v]:
                    continue
                if u not in Q or v not in Q:
                    break
                (plus if D[u] == D[v] else minus).append(Q[u]+Q[v])
            else:
                if len(plus) > len(minus):
                    plus, minus = minus, plus
                if len(plus) == 1:
                    for m in minus:
                        row = difference(m, plus[0])
                        (eq if len(minus) == 1 else strict).add(row)
    return sorted(eq), sorted(strict)


def reduce_row(pivots, row):
    r = dict(row)
    while r and max(r) in pivots:
        i = max(r)
        p = pivots[i]
        u, v = p[i], r[i]
        r = {j: z for j in r.keys() | p.keys()
             if (z := u*r.get(j, 0) - v*p.get(j, 0))}
        if r:
            h = gcd(*r.values())
            r = {j: z//h for j, z in r.items()}
    return r


def quotient(eq):
    pivots = {}
    for row in eq:
        r = reduce_row(pivots, row)
        if r:
            pivots[max(r)] = r
    free = sorted(set(range(60))-set(pivots))
    M = []
    for i in range(60):
        if i not in pivots:
            M.append([Fraction(int(j == i)) for j in free])
        else:
            p = pivots[i]
            M.append([-Fraction(sum(M[j][k]*z for j, z in p.items() if j < i), p[i])
                      for k in range(len(free))])
    d = lcm(*(x.denominator for row in M for x in row))
    return pivots, free, d, [[int(d*x) for x in row] for row in M]


def contradiction(eq, rows):
    """Use pivot steps only to locate a certificate. Recheck it on original rows."""
    pivots, free, d, M = quotient(eq)
    basis = [rows.index(((i, 1),)) for i in free]
    for step in range(3000):
        x = list(map(sum, M))
        p = next((k for k, t in enumerate(rows) if sum(x[i]*z for i, z in t) < d), None)
        if p is None:
            return False
        r = [sum(M[i][j]*z for i, z in rows[p]) for j in range(len(free))]
        if not any(z > 0 for z in r):
            # A positive sum of strict rows vanishes modulo the equations.
            assert d > 0
            witness = Counter({i: d*z for i, z in rows[p]})
            for j, t in enumerate(r):
                assert t <= 0
                for i, z in rows[basis[j]]:
                    witness[i] -= t*z
            assert not reduce_row(pivots, ((i, z) for i, z in witness.items() if z))
            return True
        j = min((k for k, z in enumerate(r) if z > 0),
                key=lambda k: (-r[k] if step < 200 else 0, basis[k]))
        w = r[j]
        r[j] -= d
        M = [[w*z-row[j]*u for z, u in zip(row, r)] for row in M]
        d *= w
        h = gcd(d, *(gcd(*row) for row in M))
        M = [[z//h for z in row] for row in M]
        d //= h
        basis[j] = p
    return False


def exceptional(G):
    v = coordinates(G, {0: (1, 0, 0), 1: (0, 1, 0), 3: (0, a, 1), 5: (b, 0, 1)})
    A, B = a*a, b*b
    F = A*B-A+B
    H = A*B+A+B
    T = A*A*B+2*A*B+A+B
    Z = (A*A-1)**2+A**3+(A+1)**3*B**2+2*(A+1)*B
    assert (25, 26) in G
    assert dot(v[26], v[25]) == -b*(B+1)**2*H**2*F**2*T**2*Z
    assert cross(v[8], v[15]) == (-a*b*F, (B+1)*F, -a*F)


def classify(G, B):
    for k, name in ((2, 'I'), (4, 'II'), (5, 'III')):
        if G == edges(lists[k]):
            return name
    if G == edges('012 034 157 29B 36A 48C 56D 78E 9AG BFH CIJ DKM EFL GNP HIQ JOR KLS MNO PQT RST'):
        exceptional(G)
        return 'excluded'
    # The first ten vertices form a decagon. Its ten spoke
    # neighbours form two pentagons stepping by two.
    p = [0, 1, 4, 10, 16, 19, 18, 15, 9, 3, 2, 5, 6, 11, 12, 17, 13, 14, 7, 8]
    dual = {pair(i, j) for i, j in combinations(range(20), 2)
            if set(B[p[i]]) & set(B[p[j]])}
    model = {(i, i+10) for i in range(10)}
    model.update(pair(i, (i+1)%10) for i in range(10))
    model.update(pair(i+10, (i+2)%10+10) for i in range(10))
    assert dual == model
    return 'dodecahedron'


if __name__ == '__main__':
    assert __debug__
    graphs = set()
    counts = Counter()
    seen = 0
    loaded = None
    for line in sys.stdin:
        if line.startswith('>'):
            graph = line[1:].strip()
            continue
        if graph != loaded:
            loaded = graph
            graphs.add(graph)
            G = read(graph)
            B = [t for t in combinations(range(30), 3)
                 if all(e in G for e in combinations(t, 2))]
            assert len(B) == 20
        _, signs = line.split()
        assert len(signs) == 435
        seen += 1
        if contradiction(*constraints(G, B, signs)):
            counts['logs'] += 1
        else:
            counts[classify(G, B)] += 1
    print(len(graphs), 'graphs', seen, 'assignments', counts)
    assert len(graphs) == 182 and seen == 279 and counts['logs'] == 248
