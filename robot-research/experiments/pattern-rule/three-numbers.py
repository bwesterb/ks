#!/usr/bin/env python3
"""three-numbers.py FILE.g6 [LINE ...] : the pattern rule with three numbers from space.

In a system, at a random direction, a base fails with chance g, fails with one given neighbour in the
circle with chance at most k, and with two given neighbours of different rays with chance at most h.
Prints the least total cost of weights that add up to at least 1 for every set without a right angle.
Below 1: the graph is no system.  First with the numbers proved in Lean, then with the true ones
(k and h numerical).  Needs numpy and scipy; up to two minutes per graph."""
import sys, itertools, numpy as np
from scipy.optimize import linprog
def g6(s):
    d = [ord(c) - 63 for c in s]; n = d[0]; b = [x >> k & 1 for x in d[1:] for k in range(5, -1, -1)]
    return n, [p for p, q in zip([(i, j) for j in range(n) for i in range(j)], b) if q]
def values(s):
    n, E = g6(s); N = [0] * n
    for a, b in E: N[a] |= 1 << b; N[b] |= 1 << a
    T = [(a, b, c) for a, b in E for c in range(b + 1, n) if N[a] >> c & 1 and N[b] >> c & 1]
    S = []; todo = [(0, 0, 0)]  # every set without a right angle
    while todo:
        v, D, X = todo.pop()
        if v == n: S.append(D); continue
        todo.append((v + 1, D, X))
        if not X >> v & 1: todo.append((v + 1, D | 1 << v, X | N[v]))
    S = np.array(S, dtype=np.int64); has = np.array([(S >> v & 1).astype(bool) for v in range(n)]); rows = []; kind = []
    for t in T:
        m = ~(has[t[0]] | has[t[1]] | has[t[2]]); rows.append(m); kind.append(0)
        nb = [(a, v) for a in t for v in range(n) if N[a] >> v & 1 and v not in t]
        for a, v in nb: rows.append(m & has[v]); kind.append(1)
        for (a, v), (b, w) in itertools.combinations(nb, 2):
            if a != b and v != w and not N[v] >> w & 1: rows.append(m & has[v] & has[w]); kind.append(2)
    A = np.unique(np.array(rows), axis=1).astype(float); A = A[:, A.sum(0).argsort()]; out = []
    for g, k, h in ((.12133, .05153, .12133 / 4), (.12133, .0510, .0226)):
        c = np.array([g, k, h])[kind]; act = list(range(min(1500, A.shape[1])))
        while True:                                   # add violated conditions until none is left
            r = linprog(c, A_ub=-A[:, act].T, b_ub=-np.ones(len(act)), bounds=(0, None), method='highs')
            if r.status: out.append(float('inf')); break      # a colouring: no weights exist
            lhs = r.x @ A; bad = np.where(lhs < 1 - 1e-7)[0]
            if not len(bad): out.append(r.fun); break
            act += list(bad[lhs[bad].argsort()[:600]])
    return n, len(T), out
if __name__ == '__main__':
    L = [l.split() for l in open(sys.argv[1]) if l.strip()]
    for i in map(int, sys.argv[2:]) if len(sys.argv) > 2 else range(len(L)):
        n, t, (a, b) = values(L[i][0]); print(i, ' '.join(L[i][1:]), 'rays', n, 'bases', t, 'Lean numbers %.4f' % a, 'true numbers %.4f' % b, flush=True)
