#!/usr/bin/env python3
""" Heuristic numerical embedding screen (proves nothing when it fails).
    For each graph6 line (optional CAND prefix) runs Levenberg-Marquardt from
    random starts on  u.v = 0 (edges), |v|^2 = 1, and reports the best
    non-degenerate solution found: residual and smallest |u x v|.
    Usage: numemb.py STARTS < graphs      prints  HIT/miss lines """
import sys
import numpy as np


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


def solve(n, edges, rng, iters=80):
    E = np.array(edges)
    m = len(edges)
    X = rng.normal(size=(n, 3))
    X /= np.linalg.norm(X, axis=1)[:, None]
    lam = 1e-2
    ar = np.arange(m)

    def res(X):
        return np.concatenate([np.sum(X[E[:, 0]] * X[E[:, 1]], axis=1),
                               np.sum(X * X, axis=1) - 1])
    r = res(X)
    f = r @ r
    for _ in range(iters):
        J = np.zeros((m + n, 3 * n))
        for c in range(3):
            J[ar, 3 * E[:, 0] + c] = X[E[:, 1], c]
            J[ar, 3 * E[:, 1] + c] = X[E[:, 0], c]
            J[m + np.arange(n), 3 * np.arange(n) + c] = 2 * X[:, c]
        A = J.T @ J
        g = J.T @ r
        while True:
            d = np.linalg.solve(A + lam * np.eye(3 * n), -g)
            X2 = X + d.reshape(n, 3)
            r2 = res(X2)
            f2 = r2 @ r2
            if f2 < f:
                X, r, f = X2, r2, f2
                lam = max(lam / 3, 1e-12)
                break
            lam *= 4
            if lam > 1e8:
                return f, X
        if f < 1e-26:
            break
    return f, X


def mincross(X):
    X = X / np.linalg.norm(X, axis=1)[:, None]
    G = np.abs(X @ X.T)
    np.fill_diagonal(G, 0)
    return float(np.sqrt(max(0.0, 1 - G.max() ** 2)))


starts = int(sys.argv[1])
rng = np.random.default_rng(1)
for line in sys.stdin:
    name = line.split()[-1]
    n, edges = g6(name)
    best = (0.0, None)
    conv = 0
    for s in range(starts):
        f, X = solve(n, edges, rng)
        if f < 1e-20:
            conv += 1
            mc = mincross(X)
            if mc > best[0]:
                best = (mc, f)
            if mc > 1e-4:
                break
    print('%s %s converged=%d/%d mincross=%.3g' %
          ('HIT' if best[0] > 1e-4 else 'miss', name, conv, s + 1, best[0]))
    sys.stdout.flush()
