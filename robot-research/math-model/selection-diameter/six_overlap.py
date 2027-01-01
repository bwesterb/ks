"""Exhaustive part of 088j. Use Python 3.10+ and a C++20 compiler."""
from collections import Counter
from itertools import combinations, permutations, product
from math import lcm
from pathlib import Path
import lzma
import os
import subprocess
import tempfile

import six_cap as six
import five
import five_patterns as fp
import terminals
from propagation import positive_definite

assert __debug__
HERE = Path(__file__).resolve().parent
SPECIAL = '6', '45_000111'
CONTACTS = ((0, 2), (0, 6), (1, 4), (1, 8), (2, 5), (3, 9), (3, 10), (7, 11))
PAIRS = tuple((i, i+1) for i in range(0, 12, 2))
INSTANCE = PAIRS, CONTACTS, (0, 0, 0, 1, 1, 1), ()


def key(chain):
    """As in terminals.code, sorting signatures before minimising."""
    m = len(chain)
    slots = []
    for i, row in enumerate(chain):
        s = [(j,) for j in row]
        if i < m-1:
            s.append(tuple(j+2 for j in range(i+1, m) if i+2 in chain[j]))
        slots.append(s)
    signatures = [sorted((len(t), sum(a < 2 for a in t)) for t in s) for s in slots]
    parts = [tuple(i+2 for i, r in enumerate(signatures) if r == list(t))
             for t in sorted(set(map(tuple, signatures)))]
    best = None
    for blocks in product(*(permutations(p) for p in parts)):
        order = sum(blocks, ())
        for poles in [(0, 1), (1, 0)]:
            p = [(poles+order).index(i) for i in range(m+2)]
            code = tuple(tuple(sorted(tuple(sorted(p[r] for r in t))
                                      for t in slots[j-2])) for j in order)
            if best is None or code < best:
                best = code
    return best


def fused():
    seen = set()
    for chain in terminals.lists(5):
        code = key(chain)
        if code not in seen:
            seen.add(code)
            yield terminals.name(chain), five.forced(chain)


def options(pairs, sources):
    for P in product(range(sources), repeat=len(pairs)):
        if sources-1 not in P or P > tuple(1-x if x < 2 else x for x in P):
            continue
        if all(P[i] != P[j] or set(pairs[i]).isdisjoint(pairs[j])
               for i, j in combinations(range(len(P)), 2)):
            yield P


def first():
    for i, (H, E) in enumerate(fp.patterns()):
        n = fp.vertices(H)
        pairs = [t for t in H if len(t) == 2]
        for P in options(pairs, 3):
            # Slot n+2 is forced. Restore the missing normals that it blocks.
            V, U = [(n, n+1, n+2)], list(E)
            others, poles = [], []
            k = n+3
            for t, p in zip(pairs, P):
                if p == 2:
                    V.append(t+(k,))
                    U.append((n+2, k))
                    k += 1
                else:
                    others.append(t)
                    poles.append(p)
            V += [t for t in H if len(t) == 3]+others
            yield f'{i}_'+''.join(map(str, P)), (V, U, poles, [(0, n), (1, n+1)])


def regular(binary, pairs, n, expected):
    groups = list(six.systems(pairs))
    assert len(groups) == n
    patterns = 0
    for i, (H, E) in enumerate(six.generate(binary, groups)):
        patterns += 1
        for P in options([t for t in H if len(t) == 2], 2):
            yield f'{i}_'+''.join(map(str, P)), (H, E, P, ())
    assert patterns == expected


def sub(x, y):
    return x+[(i, -c) for i, c in y]


def mul(x, a):
    return [(i, c*a) for i, c in x]


def projected(H, extra, P, zero, v):
    """Vector variables after linear elimination, then the scalar zero forms."""
    n = fp.vertices(H)
    m = 2 if v == -1 else 3
    assert -1 <= v < n
    graph = fp.edges(H)+list(extra)
    pairs = [t for t in H if len(t) == 2]
    full = [t for t in H if len(t) == 3]
    assert len(pairs) == len(P)

    def ix(a, j):
        return a*(n+1)+j

    eqs = []
    for a in range(m):
        for t in full+[t for t, p in zip(pairs, P) if p == a]:
            eqs.append((ix(a, n), [ix(a, j) for j in t]))
    for a, j in zero:
        eqs.append((ix(a, j), []))
    if m == 3:
        eqs += [(ix(2, n), [ix(0, v)]), (ix(2, v), [ix(2, n)])]
        for i, j in graph:
            if v in (i, j):
                eqs.append((ix(2, i+j-v), []))
    B, d = five.eliminate(m*(n+1), eqs)
    Y = [[B[ix(a, j)] for j in range(n)] for a in range(m)]
    X = [B[ix(a, n)] for a in range(m)]
    zeros = []
    for a in range(m):
        for b in range(m):
            zeros.extend((sub(Y[a][j], X[a]), Y[b][j]) for j in range(n))
            zeros.extend((Y[a][i], Y[b][j]) for i, j in graph)
    zeros.append((sub(X[0], X[1]), X[0]+X[1]))
    return d, X, Y, zeros, graph


def add(matrix, x, y, w):
    if w:
        for i, a in x:
            for j, b in y:
                matrix[i][j] += w*a*b
                matrix[j][i] += w*a*b


def leaf(d, X, zeros, branches, scale, *weights):
    # Bound 369/500. Double the quadratic form, clearing all denominators.
    assert scale > 0 and len(weights) == len(zeros)+len(branches)
    den = lcm(500, *(s for s, x, y in branches))
    M = [[0]*d for _ in range(d)]
    for x in X[:2]:
        add(M, x, x, (den//500)*369*scale)
    add(M, X[0], X[1], -2*den*scale)
    for (x, y), w in zip(zeros, weights):
        add(M, x, y, w*den)
    for (s, x, y), w in zip(branches, weights[len(zeros):]):
        assert w >= 0
        add(M, x, y, -w*(den//s))
    positive_definite(M)


def verify(args, v, lines, count):
    d, X, Y, zeros, graph = projected(*args, v)
    count['extended' if v >= 0 else 'basic'] += 1

    def visit(branches):
        op, *row = next(lines).split()
        count[op] += 1
        if op == 'L':
            leaf(d, X, zeros, branches, *map(int, row))
            return
        assert op == 'W'
        i, j, a, b, c, *site = map(int, row)
        assert 0 <= i < j < len(X)
        scale = max(abs(a), abs(b), abs(c))**2
        assert scale
        if len(site) == 1:
            k, = site
            assert 0 <= k < len(Y[0])
            U, V = Y[i][k], Y[j][k]
        else:
            k, l = site
            assert (k, l) in graph
            U, V = (sub(sub(X[t], Y[t][k]), Y[t][l]) for t in (i, j))
        # R, S lie in the same one-dimensional subspace.
        R, S = mul(U, a), mul(V, b)+mul(U, c)
        for sign in (1, -1):
            for x, y in [(R, S), (S, R)]:
                visit(branches+[(scale, x, sub(mul(y, sign), x))])

    visit([])


def test(binary, lines):
    def cases():
        for b, n, k, expected in [(6, 37, 68, 1308), (5, 120, 338, 3814),
                                  (4, 253, 463, 2967), (3, 323, 109, 326),
                                  (2, 280, 0, 0)]:
            yield str(b), expected, regular(binary, b, n, k)
        yield 'first', 1447, first()
        yield 'fused', 817, fused()

    for group, expected, rows in cases():
        count = Counter()
        for label, args in rows:
            op, g, l, v = next(lines).split()
            assert (op, g, l) == ('P', group, label)
            if (group, label) == SPECIAL:
                assert args == INSTANCE and next(lines).strip() == 'X'
                count['exceptional'] += 1
            else:
                verify(args, int(v), lines, count)
        assert count['basic']+count['extended']+count['exceptional'] == expected
        print(group, expected, dict(count), flush=True)
    assert next(lines, None) is None


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / 'six_patterns'
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++20',
                        HERE / 'six_patterns.cpp', '-o', binary], check=True)
        with lzma.open(HERE / 'six_overlap.txt.xz', 'rt') as lines:
            test(binary, lines)
