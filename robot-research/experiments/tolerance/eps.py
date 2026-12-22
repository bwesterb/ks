#!/usr/bin/env python3
"""eps(G) = min over unit vectors u_v in R^3 of max over edges |<u_a,u_b>|.
Numerical (multi-start L-BFGS on a p-norm, then SLSQP on the minimax): an UPPER bound.
usage: eps.py file.g6 [starts] [procs]   -> lines: index n edges eps g6"""
import sys
sys.path[:0] = ['/home/claude/ks-results/agents/tolerance/py', '/home/claude/ks-results/agents/t3/root/usr/lib/python3/dist-packages']
import numpy as np
from scipy.optimize import minimize
from multiprocessing import Pool

def g6(s):
    d = [ord(c) - 63 for c in s.strip()]
    n = d[0]; bits = []
    for x in d[1:]:
        bits += [(x >> k) & 1 for k in range(5, -1, -1)]
    E = []; k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: E.append((i, j))
            k += 1
    return n, E

def colourable(n, E):
    adj = [set() for _ in range(n)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
    T = [(a, b, c) for a, b in E for c in adj[a] & adj[b] if c > b]
    col = [-1] * n
    def ok():
        for a, b, c in T:
            s = [col[a], col[b], col[c]]
            if s.count(1) > 1 or s.count(0) == 3: return False
        return True
    order = sorted(range(n), key=lambda v: -len(adj[v]))
    def rec(k):
        if k == n: return True
        v = order[k]
        for c in (1, 0):
            if c == 1 and any(col[w] == 1 for w in adj[v]): continue
            col[v] = c
            if ok() and rec(k + 1): return True
        col[v] = -1
        return False
    return rec(0)

def eps(n, E, starts=40, seed=0):
    rng = np.random.default_rng(seed)
    A = np.array([a for a, b in E]); B = np.array([b for a, b in E]); m = len(E)
    def unit(x):
        U = x.reshape(n, 3); return U / np.linalg.norm(U, axis=1)[:, None]
    def fp(x, p):
        U = x.reshape(n, 3); r = np.linalg.norm(U, axis=1)[:, None]; V = U / r
        ip = (V[A] * V[B]).sum(1)
        f = (ip ** p).sum()
        g = p * ip ** (p - 1)
        GV = np.zeros((n, 3)); np.add.at(GV, A, g[:, None] * V[B]); np.add.at(GV, B, g[:, None] * V[A])
        GU = (GV - (GV * V).sum(1)[:, None] * V) / r
        return f, GU.ravel()
    cons = [{'type': 'ineq', 'fun': lambda z: z[-1] - (z[:-1].reshape(n, 3)[A] * z[:-1].reshape(n, 3)[B]).sum(1)},
            {'type': 'ineq', 'fun': lambda z: z[-1] + (z[:-1].reshape(n, 3)[A] * z[:-1].reshape(n, 3)[B]).sum(1)},
            {'type': 'eq', 'fun': lambda z: (z[:-1].reshape(n, 3) ** 2).sum(1) - 1}]
    best = 9; bestU = None
    for s in range(starts):
        x = rng.normal(size=3 * n)
        for p in (2, 4, 8):
            x = minimize(fp, x, args=(p,), jac=True, method='L-BFGS-B', options={'maxiter': 2000}).x
            x = unit(x).ravel()
        U = unit(x); t = np.abs((U[A] * U[B]).sum(1)).max()
        r = minimize(lambda z: z[-1], np.append(U.ravel(), t), jac=lambda z: np.append(np.zeros(3 * n), 1.0),
                     constraints=cons, method='SLSQP', options={'maxiter': 300, 'ftol': 1e-12})
        U2 = unit(r.x[:-1]); t2 = np.abs((U2[A] * U2[B]).sum(1)).max()
        t = min(t, t2)
        if t2 <= t: U = U2
        if t < best: best = t; bestU = U
    return best, bestU

def work(a):
    i, s, starts = a
    n, E = g6(s)
    e, U = eps(n, E, starts, seed=i)
    return i, n, len(E), e, s.strip()

if __name__ == '__main__':
    L = [l for l in open(sys.argv[1]) if l.strip()]
    starts = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    with Pool(procs) as P:
        for r in P.imap(work, [(i, s, starts) for i, s in enumerate(L)]):
            print('%d %d %d %.6f %s' % r, flush=True)
