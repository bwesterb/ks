"""check.py : the two sets in this directory.  Python 3, no packages.

For each: not colourable, and colourable as soon as any one ray is left out.
For blocks-136 also the count behind it: leave out the right angle between the two rays that lie in one base only; the
rest falls apart into two blocks with an odd number of bases, in which every other ray lies in two bases."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.setrecursionlimit(10000)
def load(f): return [tuple(map(float, l.split())) for l in open(os.path.join(HERE, f)) if l.strip() and l[0] != '#']
def graph(V):
    n = len(V); A = [set() for _ in V]; gap = 1
    for i in range(n):
        for j in range(i):
            c = abs(sum(x * y for x, y in zip(V[i], V[j])))
            if c < 1e-9: A[i].add(j); A[j].add(i)
            else: gap = min(gap, c)
    return A, [(i, j, k) for i in range(n) for j in A[i] if j > i for k in A[i] & A[j] if k > j], gap
def colour(A, T):
    def go(o, z, R):
        R = [t for t in R if not o & set(t)]; best = None
        for t in R:
            f = [v for v in t if v not in z]
            if best is None or len(f) < len(best): best = f
            if len(f) < 2: break
        if best is None: return True
        for v in best:
            if go(o | {v}, z | A[v], R): return True
            z = z | {v}
        return False
    return go(frozenset(), frozenset(), T)
for f in ('ring-39.txt', 'blocks-136.txt'):
    V = load(f); A, T, gap = graph(V); n = len(V)
    print(f, n, 'rays', len(T), 'bases, most right angles at a ray', max(map(len, A)), '| next smallest |cosine| %.1e' % gap, flush=True)
    print('  colourable:', colour(A, T), '| rays that can go:', [v for v in range(n) if not colour(A, [t for t in T if v not in t])], flush=True)
    if f[0] == 'b':
        I = [[k for k, t in enumerate(T) if v in t] for v in range(n)]; end = [v for v in range(n) if len(I[v]) == 1]; assert all(len(i) in (1, 2) for i in I) and end[1] in A[end[0]]
        p = list(range(len(T)))
        def r(x):
            while p[x] != x: x = p[x]
            return x
        for i in I:
            if len(i) == 2: p[r(i[0])] = r(i[1])
        print('  bases per block:', sorted(sum(r(x) == y for x in p) for y in {r(x) for x in p}), '| the two end rays are perpendicular')
