"""cap-rule.py FILE.g6 [PART/PARTS] [all] : the cap rule with two numbers (round 36).

For a ray v: weights on the events "base t fails, one given neighbour of t is in the circle" (share at most K) and "two given neighbours
at different rays of t are" (at most H), such that every set without a right angle that contains v is paid at least 1.  In a system
they cost at least C = 1 - 1/sqrt 2 = 0.29289 for every v.  All sets are listed, so the condition is checked for each of them.
Stops at the first ray that costs less than C; with `all` it prints the cheapest of all rays.  Needs numpy and scipy; up to about 34 rays."""
import sys, time
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
G, K, H, C = .121321, .05072, .0226, .2928932      # H: certified table (notebook 37), the largest found is .0224

def g6(s):
    d = [ord(z) - 63 for z in s]; n = d[0]; b = [(x >> i) & 1 for x in d[1:] for i in range(5, -1, -1)]; A = [set() for _ in range(n)]; i = 0
    for y in range(n):
        for x in range(y):
            if b[i]: A[x].add(y); A[y].add(x)
            i += 1
    return n, A

def cost(n, A, T, v, stop):
    S = np.array([1 << v], np.uint64); M = [np.uint64(sum(1 << u for u in a)) for a in A]
    for u in range(n):
        if u != v and u not in A[v]: S = np.concatenate([S, S[(S & M[u]) == 0] | np.uint64(1 << u)])
    R = []
    for t in T:
        if v in t: continue
        nb = {}
        for x in t:
            for u in A[x] - set(t) - A[v]: nb.setdefault(u, set()).add(x)
        R += [(t, (), G)] + [(t, (u,), K) for u in nb]
        R += [(t, (u, w), H) for u, w in combinations(sorted(nb), 2) if w not in A[u] and len(nb[u] | nb[w]) > 1]
    tm = np.array([sum(1 << x for x in r[0]) for r in R], np.uint64); ym = np.array([sum(1 << x for x in r[1]) for r in R], np.uint64)
    rng = np.random.default_rng(1); f = lambda D: (((D[:, None] & tm) == 0) & ((D[:, None] & ym) == ym)).astype(float)
    cons = f(S[rng.choice(len(S), min(len(S), 150), replace=False)])
    while True:
        r = linprog([x[2] for x in R], A_ub=-cons, b_ub=-np.ones(len(cons)), method='highs')
        if r.status == 2: return 9, False           # v is not forced to 0 without its own bases
        if r.fun >= stop: return r.fun, False       # the cost is at least this
        tot = np.zeros(len(S))
        for i in np.nonzero(r.x > 1e-9)[0]: tot += r.x[i] * (((S & tm[i]) == 0) & ((S & ym[i]) == ym[i]))
        if tot.min() > 1 - 1e-7: return r.fun, True
        w = np.argsort(tot)[:4000]; w = w[tot[w] < 1 - 1e-7]; cons = np.concatenate([cons, f(S[np.concatenate([w[:40], rng.permutation(w)[:80]])])])

if __name__ == '__main__':
    a, b = map(int, sys.argv[2].split('/')) if len(sys.argv) > 2 and '/' in sys.argv[2] else (0, 1); full = 'all' in sys.argv
    for i, s in enumerate(l.split()[0] for l in open(sys.argv[1]) if l.strip()):
        if i % b != a: continue
        n, A = g6(s); T = [t for t in combinations(range(n), 3) if t[1] in A[t[0]] and t[2] in A[t[0]] and t[2] in A[t[1]]]; best = (9, None); below = 0
        for v in sorted(range(n), key=lambda v: -len(A[v])):
            x, done = cost(n, A, T, v, best[0] if full and best[0] > C else C)
            if done or not full: best = min(best, (x, v))
            below += done and x < C
            if below and not full: break
        print(i, n, 'rays', len(T), 'bases', 'EXCLUDED' if below else 'passes', 'cost %.4f ray %s' % best, 'rays below %d' % below if full else '', flush=True)
