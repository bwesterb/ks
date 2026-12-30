#!/usr/bin/env python3
"""one-split.py FILE.g6 .. [-n MAX] : one case distinction (round 38, section 3).  Needs numpy.
c(v,w) = squared cosine of the angle of two rays.  Intervals for every c, shrunk only by what holds for every position in space:
  the three c of a ray and a base add up to 1; for two orthogonal rays at most 1; four in a row p-a-b-q: c(p,q) = (1-c(p,b))(1-c(a,q)).
No bound that comes from colourings.  Split: for one pair, c >= 1/2 (at most 45 degrees) or c <= 1/2.  If both end in an empty interval the
graph has no position in space.  Pairs tried: u orthogonal to one ray of a base, y another ray of that base, in random order (at most MAX, 400).
Floating point; an empty interval needs a gap of 1e-6.  Rule 2 (round 22, in Lean): an extra right angle leaves at least four bases without
either ray or a neighbour of them; the last columns count the graphs that break it."""
import sys, random
from collections import Counter
from itertools import combinations
import numpy as np
E = 1e-9
def g6(s):
    d = [ord(c) - 63 for c in s]; n = d[0]; b = [x >> i & 1 for x in d[1:] for i in range(5, -1, -1)]; A = [set() for _ in range(n)]
    for k, (i, j) in enumerate((i, j) for j in range(1, n) for i in range(j)):
        if b[k]: A[i].add(j); A[j].add(i)
    return A
def tri(A): return [(a, b, c) for a in range(len(A)) for b in A[a] if b > a for c in A[a] & A[b] if c > b]
class Graph:
    def __init__(s, A):
        n = s.n = len(A); s.A = A; s.T = np.array(tri(A)); s.ED = np.array([(a, b) for a in range(n) for b in A[a]])
        s.P = np.array([(p, a, b, q) for a in range(n) for b in A[a] for p in A[a] for q in A[b] if p != b and q != a and p < q and p not in A[b] and q not in A[a]])
        s.lo = np.eye(n); s.hi = np.ones((n, n))
        for u in range(n):
            for w in A[u]: s.hi[u, w] = 0
    def dead(s, lo, hi, rounds=80):
        n, T, ED = s.n, s.T, s.ED; V = np.arange(n)[:, None]; p, a, b, q = s.P.T
        def up(M, i, j, v, f): f.at(M, (i, j), v); f.at(M, (j, i), v)
        for _ in range(rounds):
            t0 = (hi - lo).sum()
            for k in range(3):
                x, y, z = T[:, k], T[:, k - 1], T[:, k - 2]; I = np.broadcast_to(V, (n, len(x))); J = np.broadcast_to(x, (n, len(x)))
                up(hi, I, J, 1 - lo[:, y] - lo[:, z] + E, np.minimum); up(lo, I, J, 1 - hi[:, y] - hi[:, z] - E, np.maximum)
            I = np.broadcast_to(V, (n, len(ED))); J = np.broadcast_to(ED[:, 0], (n, len(ED))); up(hi, I, J, 1 - lo[:, ED[:, 1]] + E, np.minimum)
            up(hi, p, q, (1 - lo[p, b]) * (1 - lo[a, q]) + E, np.minimum); up(lo, p, q, (1 - hi[p, b]) * (1 - hi[a, q]) - E, np.maximum)
            for (i, j), (k, l) in (((p, b), (a, q)), ((a, q), (p, b))):
                m = 1 - lo[k, l]; g = m > 1e-6; up(hi, i[g], j[g], 1 - lo[p, q][g] / m[g] + E, np.minimum)
                m = 1 - hi[k, l]; g = m > 1e-6; up(lo, i[g], j[g], np.maximum(0, 1 - hi[p, q][g] / m[g]) - E, np.maximum)
            if (lo > hi + 1e-6).any(): return True
            if t0 - (hi - lo).sum() < 1e-4: return False
        return False
    def pairs(s): return sorted({(v, y) for v in range(s.n) for t in s.T.tolist() if v not in t and sum(x in s.A[v] for x in t) == 1 for y in t if y not in s.A[v]})
    def half(s, u, y, near):
        lo, hi = s.lo.copy(), s.hi.copy(); (lo if near else hi)[[u, y], [y, u]] = .5; return s.dead(lo, hi)
    def split(s, limit=400, seed=0):
        if s.dead(s.lo.copy(), s.hi.copy()): return ()
        L = s.pairs(); random.Random(seed).shuffle(L)
        return next(((u, y) for u, y in L[:limit] if s.half(u, y, True) and s.half(u, y, False)), None)
def rule2(A): T = tri(A); return min((sum(not (A[u] | A[x] | {u, x}) & set(t) for t in T) for u in range(len(A)) for x in A[u] if not A[u] & A[x]), default=99)
if __name__ == '__main__':
    a = sys.argv[1:]; k = 400
    if '-n' in a: i = a.index('-n'); k = int(a[i + 1]); del a[i:i + 2]
    for f in a:
        R = [g6(l.split()[0]) for l in open(f)]; w = [Graph(A).split(k) for A in R]; C = Counter('no split needed' if x == () else 'one split' if x else 'not excluded' for x in w)
        print(f, len(R), 'graphs:', dict(C), '| break rule 2:', sum(rule2(A) < 4 for A in R), dict(sorted(Counter((len(tri(A)), 'bases') for A in R if rule2(A) < 4).items())), flush=True)
        if len(R) == 1 and w[0]: print('  the pair:', w[0])
