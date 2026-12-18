#!/usr/bin/env python3
""" Independent numerical check of the EMB lines of embed.py:
    orthogonality of adjacent vectors, pairwise non-parallel, and
    non-010-colourability of the graph by brute force.
    Usage: verify.py < embed-output """
import ast
import itertools
import math
import sys


def g6(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        x = ord(ch) - 63
        bits += [(x >> k) & 1 for k in range(5, -1, -1)]
    edges, k = [], 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                edges.append((i, j))
            k += 1
    return n, edges


def colourable(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    tris = [t for t in itertools.combinations(range(n), 3)
            if t[1] in adj[t[0]] and t[2] in adj[t[0]] and t[2] in adj[t[1]]]

    def rec(i, ones, zeros):
        # ones: vertices coloured 1; zeros: vertices forced 0
        while i < len(tris) and any(v in ones for v in tris[i]):
            if sum(v in ones for v in tris[i]) > 1:
                return False
            i += 1
        if i == len(tris):
            return True
        for v in tris[i]:
            if v in zeros or adj[v] & ones:
                continue
            # other vertices of all triangles through v become 0 implicitly:
            # they are neighbours of v, and neighbours of a 1 may not be 1
            if rec(i + 1, ones | {v}, zeros):
                return True
        return False
    return rec(0, frozenset(), frozenset()), len(tris)


for line in sys.stdin:
    if not line.startswith('EMB'):
        continue
    head, vecs = line.split('|')
    name = head.split()[-1]
    n, edges = g6(name)
    V = ast.literal_eval(vecs.replace('?', '').strip())
    V = [[float(x) for x in v] for v in V]
    assert len(V) == n
    U = []
    for v in V:
        r = math.sqrt(sum(x * x for x in v))
        assert r > 0
        U.append([x / r for x in v])
    maxdot = max(abs(sum(a * b for a, b in zip(U[i], U[j]))) for i, j in edges)
    es = set(edges)
    mincross = 1.0
    extra = 0
    for i, j in itertools.combinations(range(n), 2):
        a, b = U[i], U[j]
        c = [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
        mincross = min(mincross, math.sqrt(sum(x * x for x in c)))
        if (i, j) not in es and abs(sum(x * y for x, y in zip(a, b))) < 1e-7:
            extra += 1
    col, nt = colourable(n, edges)
    print('n=%d edges=%d triangles=%d max|dot| on edges=%.2e min|cross|=%.2e '
          'extra orthogonal pairs=%d colourable=%s  %s' %
          (n, len(edges), nt, maxdot, mincross, extra, col,
           'KS-OK' if maxdot < 1e-7 and mincross > 1e-6 and not col else 'NOT-KS'))
