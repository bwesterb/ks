"""Projection certificates for six-base arc obstructions without forces (101zf)."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm
from pathlib import Path
import lzma
import os
import subprocess
import tempfile

import check_six_forced as forced
from check_arc_sources import light_vertices
import six_cap as six
import six_overlap as two
import five_patterns as fp
import five

assert __debug__
HERE = Path(__file__).resolve().parent
BOUND = F(369, 500)
LIGHT = F(59, 200)


def free_pairs(H, extra):
    """Both ends occur in just one context and on just one external edge."""
    pairs = [t for t in H if len(t) == 2]
    return [i for i, t in enumerate(pairs)
            if all(sum(j in x for x in H) == sum(j in x for x in extra) == 1 for j in t)]


def words(H, extra, kind):
    pairs = [t for t in H if len(t) == 2]
    m = len(pairs)
    if kind == "D":
        yield "."*m
        return
    if kind == "G":
        free = free_pairs(H, extra)
        assert free
        for labels in product("AB", repeat=len(free)):
            if labels[0] == "A":
                yield "".join(labels[free.index(i)] if i in free else "." for i in range(m))
        return
    assert kind == "K"

    def separate(a, b):
        return set(pairs[a]).isdisjoint(pairs[b])

    for A in combinations(range(m), 2):
        if not separate(*A):
            continue
        for j in range(m):
            if j not in A:
                yield "".join("A" if k in A else "T" if k == j else "." for k in range(m))
        if m == 4:
            continue
        for B in combinations([j for j in range(m) if j not in A], 2):
            if A < B and separate(*B):
                yield "".join("A" if k in A else "B" if k in B else "." for k in range(m))


def projected(H, extra, word, v):
    n = fp.vertices(H)
    edges = fp.edges(H)+list(extra)
    pairs = [t for t in H if len(t) == 2]
    triples = [t for t in combinations(range(n), 3)
               if set(combinations(t, 2)) <= set(edges)]
    assert -1 <= v < n and len(word) == len(pairs)
    m = 2+int(v >= 0)

    def ix(a, j):
        return a*(n+1)+j

    eqs = [(ix(a, n), [ix(a, j) for j in t]) for t in triples for a in range(m)]
    for t, tag in zip(pairs, word):
        if tag != ".":
            a = int(tag in "BT")
            eqs.append((ix(a, n), [ix(a, j) for j in t]))
            if tag == "T":
                eqs.extend((ix(1, j), [ix(0, j)]) for j in t)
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
    tangent = "T" in word
    zeros.append((two.sub(X[0], X[1]), X[1] if tangent else X[0]+X[1]))
    positive = []
    for j in sorted(light_vertices(H, extra)):
        s = 200 if tangent else 400
        poles = X[:1] if tangent else X[:2]
        positive.append((s, [(59, x, x) for x in poles]+[(-s, Y[0][j], Y[1][j])]))
    R = [[two.sub(two.sub(X[a], Y[a][i]), Y[a][j]) for a in range(2)]
         for (i, j), tag in zip(pairs, word) if tag == "."]
    return d, X, Y, zeros, positive, R, edges


def leaf(tangent, d, X, zeros, positive, scale, *weights):
    if not tangent:
        forced.leaf(d, X, zeros, positive, scale, *weights)
        return
    assert scale > 0 and len(weights) == len(zeros)+len(positive)
    den = lcm(500**2, *(s for s, terms in positive))
    M = [[0]*d for _ in range(d)]
    two.add(M, X[0], X[0], scale*369**2*(den//500**2))
    two.add(M, X[1], X[1], -scale*den)
    for (x, y), w in zip(zeros, weights):
        two.add(M, x, y, w*den)
    for (s, terms), w in zip(positive, weights[len(zeros):]):
        assert w >= 0 and s > 0
        for c, x, y in terms:
            two.add(M, x, y, -w*c*(den//s))
    two.positive_definite(M)


def verify(H, extra, word, v, lines, count):
    d, X, Y, zeros, positive, R, edges = projected(H, extra, word, v)
    count["extended" if v >= 0 else "basic"] += 1

    def visit(limits, branches, start=False):
        op, *row = next(lines).split()
        count[op] += 1
        if op == "X":
            assert not row and "T" not in word
            assert H == two.PAIRS and extra == two.CONTACTS
            assert word == "..ABBB" and limits == [(F(0), F(1, 8))]*2
            return
        if op == "L":
            inequalities = positive+list(forced.pair_bounds(R, limits))+branches
            leaf("T" in word, d, X, zeros, inequalities, *map(int, row))
            return
        if op == "S":
            j, = map(int, row)
            assert start and set(word) == {"."} and 0 <= j < len(R)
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


def run(binary, lines):
    # The sharper light bound, once the estimates in 101za are applied.
    assert 8*(1-BOUND**2) < (9*LIGHT-BOUND)**2
    assert (2+BOUND)*LIGHT+BOUND**2/3+BOUND**3/(27*LIGHT) > 1
    assert 2*LIGHT < BOUND
    for b, expected in [(6, 68), (5, 338), (4, 463)]:
        count = Counter()
        for i, (H, extra) in enumerate(six.generate(binary, list(six.systems(b)))):
            op, key, kind = next(lines).split()
            assert op == "P" and key == f"{b}_{i}"
            count[kind] += 1
            if key == "6_45":
                assert kind == "G" and H == two.PAIRS and extra == two.CONTACTS
            for word in words(H, extra, kind):
                token, tag, v = next(lines).split()
                assert token == "Z" and tag == word
                verify(H, extra, word, int(v), lines, count)
        assert i+1 == expected
        print("pairs", b, "patterns", expected, dict(count), flush=True)
    assert next(lines, None) is None


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=Path.home() / "tmp") as work:
        binary = Path(work) / "six_patterns"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++20",
                        six.HERE / "six_patterns.cpp", "-o", binary], check=True)
        with lzma.open(HERE / "six_regular.txt.xz", "rt") as lines:
            run(binary, lines)
