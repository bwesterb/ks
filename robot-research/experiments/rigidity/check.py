"""check.py : the sets and graphs in this directory, in whole numbers.  Python 3, no packages.

moving36-whole.txt: 36 rays, not colourable, every ray needed, and exactly one freedom: the count gives at least one, the
rank of the equations modulo a prime at most one.
flexible-graphs.g6: graphs (not embeddable as far as we know) that are not colourable, need every vertex and are flexible by count.
eleven-29.g6: 15 graphs on 29 vertices with 11 bases, three of them loose, that are not colourable.  The proofs that they are
not embeddable are in eleven-29.jsonl: python3 ../three-squares/check-cert.py eleven-29.jsonl"""
import os, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
def g6(s):
    n = ord(s[0]) - 63; b = [(ord(c) - 63) >> k & 1 for c in s[1:] for k in range(5, -1, -1)]; A = [set() for _ in range(n)]
    for (i, j), x in zip(((i, j) for j in range(n) for i in range(j)), b):
        if x: A[i].add(j); A[j].add(i)
    return A
def bases(A): return [t for t in itertools.combinations(range(len(A)), 3) if t[1] in A[t[0]] and t[2] in A[t[0]] & A[t[1]]]
def colourable(A, without=None):
    T = [t for t in bases(A) if without not in t]
    def go(one, zero):
        L = [[v for v in t if v not in zero] for t in T if not one & set(t)]
        return True if not L else any(go(one | {v}, zero | A[v]) for v in min(L, key=len))
    return go(frozenset(), frozenset())
def needed(A): return all(colourable(A, v) for v in range(len(A)))
def count(A):
    """freedoms left by the (2,3) count: 2n - 3 minus the largest independent set of right angles"""
    n = len(A); free = [2] * n; out = [[] for _ in A]; rank = 0
    def fetch(v, hold):
        seen = {v, hold}; prev = {}; st = [v]
        while st:
            x = st.pop()
            for y in out[x]:
                if y in seen: continue
                seen.add(y); prev[y] = x
                if free[y]:
                    free[y] -= 1
                    while y != v: x = prev[y]; out[x].remove(y); out[y].append(x); y = x
                    free[v] += 1; return True
                st.append(y)
        return False
    for u in range(n):
        for v in A[u]:
            if u < v:
                while free[u] < 2 and fetch(u, v): pass
                while free[v] < 2 and fetch(v, u): pass
                if free[u] + free[v] == 4: free[u] -= 1; out[u].append(v); rank += 1
    return 2 * n - 3 - rank
def rank(M, p=2 ** 31 - 1):
    M = [[x % p for x in r] for r in M]; r = 0
    for c in range(len(M[0])):
        k = next((i for i in range(r, len(M)) if M[i][c]), None)
        if k is None: continue
        M[r], M[k] = M[k], M[r]; q = pow(M[r][c], -1, p)
        for i in range(r + 1, len(M)):
            if M[i][c]: f = M[i][c] * q % p; M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r
def freedoms(V, A):
    n = len(V); M = []
    for i in range(n):
        for j in A[i]:
            if i < j: r = [0] * (3 * n); r[3*i:3*i+3] = V[j]; r[3*j:3*j+3] = V[i]; M.append(r)
        r = [0] * (3 * n); r[3*i:3*i+3] = V[i]; M.append(r)
    return 3 * n - 3 - rank(M)
if __name__ == '__main__':
    V = [tuple(map(int, l.split())) for l in open(os.path.join(HERE, 'moving36-whole.txt')) if l[0] != '#']; n = len(V)
    A = [{j for j in range(n) if j != i and sum(x * y for x, y in zip(V[i], V[j])) == 0} for i in range(n)]
    assert all(any(a[i] * b[j] != a[j] * b[i] for i, j in ((0, 1), (0, 2), (1, 2))) for a, b in itertools.combinations(V, 2))
    print('moving36-whole: %d different rays, %d right angles, colourable %s, every ray needed %s, freedoms %d (by count %d)' % (n, sum(map(len, A)) // 2, colourable(A), needed(A), freedoms(V, A), count(A)))
    for f in ('flexible-graphs.g6', 'eleven-29.g6'):
        for l in open(os.path.join(HERE, f)):
            A = g6(l.split()[0]); n = len(A); T = bases(A); sq = any(len(A[i] & A[j]) > 1 for i in range(n) for j in range(i))
            print('%s: %d vertices, %d bases, %d loose, ring of four %s, colourable %s%s, freedoms by count %d' % (f[:-3], n, len(T), sum(all(sum(v in u for u in T) == 1 for v in t) for t in T), sq, colourable(A), ', every vertex needed %s' % needed(A) if n < 29 else '', count(A)))
