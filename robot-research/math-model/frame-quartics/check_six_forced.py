"""Projection certificates for six-base arc obstructions, 101ze."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import lcm
from pathlib import Path
import lzma
import sys

assert __debug__
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "selection-diameter"))
import six_overlap as two
import five
import five_patterns as fp
import terminals

def force_code(H, E):
    """External incidences in each slot up to permutations of the contexts."""
    owner = {x: j for j, t in enumerate(H) for x in t}
    contacts = {x: [] for x in owner}
    used = set()
    for i, j in E:
        a, b = owner[i], owner[j]
        assert a != b and tuple(sorted((a, b))) not in used
        used.add(tuple(sorted((a, b))))
        contacts[i].append(b)
        contacts[j].append(a)
    signatures = [tuple(sorted(len(contacts[x]) for x in t)) for t in H]
    blocks = [tuple(i for i, s in enumerate(signatures) if s == a)
              for a in sorted(set(signatures))]
    best = None
    for parts in product(*(permutations(block) for block in blocks)):
        order = sum(parts, ())
        code = tuple(tuple(sorted(tuple(sorted(order.index(j) for j in contacts[x]))
                                  for x in H[i])) for i in order)
        if best is None or code < best:
            best = code
    return best


def fused():
    """Five forced outputs and the final slot perpendicular to output five."""
    seen, keys = set(), set()
    for chain in terminals.lists(5):
        h = tuple(tuple(max(1, j)-1 for j in t) for t in chain)
        if h in seen:
            continue
        seen.add(h)
        assert h[-1][-1] == 5
        h = h[:-1]+(h[-1][:-1],)
        H, E, K = [], [], []
        q = 6
        for i, t in enumerate(h):
            row = (i,)
            for j in t:
                if j:
                    row += (q,)
                    E.append((j-1, q))
                    q += 1
            H.append(row)
            if len(row) == 1:
                K.append(i)
        E.append((4, 5))
        key = force_code(H, E)
        if key not in keys:
            keys.add(key)
            yield "F"+terminals.name(h), (H, E, K)


def one_force():
    for i, (H, E) in enumerate(fp.patterns()):
        n = fp.vertices(H)
        pairs = [t for t in H if len(t) == 2]
        for mask in range(1, 1 << len(pairs)):
            special = [t for j, t in enumerate(pairs) if (mask >> j) & 1]
            if len(set(sum(special, ()))) != 2*len(special):
                continue
            G = [t for t in H if t not in special]+[(n,)]
            edges = list(E)
            for j, t in enumerate(special, n+1):
                G.append(t+(j,))
                edges.append((n, j))
            yield f"C{i}_{mask}", (G, edges, (n,))


def projected(args, v):
    """Use every forced orthogonal triple of the contact graph."""
    H, extra, K = args
    n = fp.vertices(H)
    edges = fp.edges(H)+list(extra)
    G = [t for t in H if len(t) == 2]
    triples = [t for t in combinations(range(n), 3)
               if set(combinations(t, 2)) <= set(edges)]
    assert -1 <= v < n
    m = 2+int(v >= 0)

    def ix(a, j):
        return a*(n+1)+j

    eqs = [(ix(a, n), [ix(a, j) for j in t]) for t in triples for a in range(m)]
    if m == 3:
        eqs += [(ix(2, n), [ix(0, v)]), (ix(2, v), [ix(2, n)])]
        eqs.extend((ix(2, i+j-v), []) for i, j in edges if v in (i, j))
    B, d = five.eliminate(m*(n+1), eqs)
    Y = [[B[ix(a, j)] for j in range(n)] for a in range(m)]
    X = [B[ix(a, n)] for a in range(m)]
    zeros = []
    for a, b in product(range(m), repeat=2):
        zeros.extend((two.sub(Y[a][j], X[a]), Y[b][j]) for j in range(n))
        zeros.extend((Y[a][i], Y[b][j]) for i, j in edges)
    zeros.append((two.sub(X[0], X[1]), X[0]+X[1]))
    positive = [(1, [(1, Y[0][j], Y[1][j]), (-1, X[0], X[1])]) for j in K]
    R = [[two.sub(two.sub(X[a], Y[a][i]), Y[a][j]) for a in range(2)]
         for i, j in G]
    return d, X, Y, zeros, positive, R, edges


def pair_bounds(R, limits):
    for (U, V), (l, h) in zip(R, limits, strict=True):
        def mix(t):
            return two.mul(U, t.denominator-t.numerator)+two.mul(V, t.numerator)

        yield l.denominator*h.denominator, [(-1, mix(l), mix(h))]


def leaf(d, X, zeros, positive, scale, *weights):
    assert scale > 0 and len(weights) == len(zeros)+len(positive)
    den = lcm(500, *(s for s, terms in positive))
    M = [[0]*d for _ in range(d)]
    for x in X[:2]:
        two.add(M, x, x, scale*369*(den//500))
    two.add(M, X[0], X[1], -2*scale*den)
    for (x, y), w in zip(zeros, weights):
        two.add(M, x, y, w*den)
    for (s, terms), w in zip(positive, weights[len(zeros):]):
        assert w >= 0 and s > 0
        for c, x, y in terms:
            two.add(M, x, y, -w*c*(den//s))
    two.positive_definite(M)


def verify(args, v, lines, count):
    d, X, Y, zeros, positive, R, edges = projected(args, v)
    count["extended" if v >= 0 else "basic"] += 1

    def visit(limits, branches, start=False):
        op, *row = next(lines).split()
        count[op] += 1
        if op == "L":
            inequalities = positive+list(pair_bounds(R, limits))+branches
            leaf(d, X, zeros, inequalities, *map(int, row))
            return
        if op == "S":
            j, = map(int, row)
            assert start and 0 <= j < len(R)
            limits[j] = (F(0), F(1, 2))
            visit(limits, branches)
            return
        if op == "B":
            j, a, b = map(int, row)
            assert 0 <= j < len(R)
            l, h = limits[j]
            t = F(a, b)
            assert l < t < h
            for piece in [(l, t), (t, h)]:
                child = limits.copy()
                child[j] = piece
                visit(child, branches)
            return
        assert op == "W"
        i, j, a, b, c, *site = map(int, row)
        assert 0 <= i < j < len(X)
        scale = max(abs(a), abs(b), abs(c))**2
        assert scale
        if len(site) == 1:
            k, = site
            assert 0 <= k < len(Y[0])
            U, V = Y[i][k], Y[j][k]
        else:
            k, r = site
            assert (k, r) in edges
            U, V = (two.sub(two.sub(X[t], Y[t][k]), Y[t][r]) for t in (i, j))
        P, Q = two.mul(U, a), two.mul(V, b)+two.mul(U, c)
        for sign in (1, -1):
            for x, y in [(P, Q), (Q, P)]:
                terms = [(1, x, two.sub(two.mul(y, sign), x))]
                visit(limits, branches+[(scale, terms)])

    visit([(F(0), F(1))]*len(R), [], True)


def run(lines):
    for gen, n in [(fused, 310), (one_force, 493)]:
        counts = Counter()
        for name, args in gen():
            op, label, v = next(lines).split()
            assert (op, label) == ("P", name)
            verify(args, int(v), lines, counts)
        assert counts["basic"]+counts["extended"] == n
        print(gen.__name__, n, dict(counts), flush=True)
    assert next(lines, None) is None


if __name__ == "__main__":
    with lzma.open(HERE / "six_forced.txt.xz", "rt") as lines:
        run(lines)
