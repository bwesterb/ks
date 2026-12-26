"""Colouring rules and triangle rules on sets of rays (round 22).  Needs numpy, scipy.
python3 check.py : Conway-Kochen, Peres, the cover of 28 rays, the 33 integer rays, s35.txt, sep37.txt
Per set: rays, orthogonal pairs, bases, colourings; the number of colourings that are clumps, fit in a wedge, are not
balanced; the least soft-cap weight over 200,000 arrows; the least number of bases off a vertex and off an edge."""
import json, os, sys, itertools, numpy as np
from scipy.optimize import linprog
H = os.path.dirname(os.path.abspath(__file__)); rng = np.random.default_rng(1)

def rays33():                                  # coordinates up to 2, squared length 1, 2, 5 or 9
    return [v for v in itertools.product(range(-2, 3), repeat=3) if sum(x * x for x in v) in (1, 2, 5, 9) and next(x for x in v if x) > 0]

def analyse(name, R):
    V = np.array(R, float); V /= np.linalg.norm(V, axis=1)[:, None]; n = len(V)
    A = [{int(j) for j in np.nonzero(abs(V @ V[i]) < 1e-7)[0]} for i in range(n)]
    B = [t for t in itertools.combinations(range(n), 3) if t[1] in A[t[0]] and t[2] in A[t[0]] and t[2] in A[t[1]]]
    out = []
    def rec(one, zero):                        # all colourings: exactly one 1 per base, no two orthogonal 1s
        open_ = [[v for v in b if v not in zero] for b in B if not one & set(b)]
        if not open_: out.append(sorted(one)); return
        b = min(open_, key=len); z = set(zero)
        for v in b:
            if v not in z: rec(one | {v}, z | A[v]); z.add(v)
    rec(frozenset(), frozenset()); C = sorted(set(map(tuple, out)))
    U = rng.normal(size=(200000, 3)); U /= np.linalg.norm(U, axis=1)[:, None]
    W = rng.normal(size=(200000, 3)); W -= (W * U).sum(1)[:, None] * U
    clump = wedge = free = 0; soft = np.inf
    for c in C:
        X = V[list(c)]; F = (X @ X.T) ** 2; clump += F.mean(1).min() > 1 / 3 + 1e-9
        wedge += ((U @ X.T) * (W @ X.T)).min(1).max() > 0
        soft = min(soft, np.maximum(0, 1 - 2 * (U @ X.T) ** 2).sum(1).min())
        M = np.array([[x[i] * x[j] for x in X] for i, j in ((0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2))])
        free += linprog(np.zeros(len(X)), A_eq=M, b_eq=[1, 1, 1, 0, 0, 0], bounds=(0, None)).status == 2
    off = lambda N: sum(not N & set(b) for b in B)
    g1 = min(off(A[v]) for v in range(n)); E = [(u, v) for u in range(n) for v in A[u] if u < v and not A[u] & A[v]]
    g2 = min((off(A[u] | A[v]) for u, v in E), default=None)
    print('%-15s rays %d pairs %d bases %d colourings %d | clump %d wedge %d not balanced %d soft %s | off a vertex %s, off an edge %s'
          % (name, n, sum(map(len, A)) // 2, len(B), len(C), clump, wedge, free, '%.2f' % soft if C else '-', g1, g2), flush=True)

if __name__ == '__main__':
    sys.path.insert(0, os.path.join(H, '../../writeup/figures')); import fig
    D = json.load(open(os.path.join(H, '../../writeup/figures/data.json')))
    analyse('Conway-Kochen', fig.system('ck31')); analyse('Peres', fig.system('peres33')); analyse('cover 28', D['cover28']['rays']); analyse('33 integer rays', rays33())
    for f in ('s35.txt', 'sep37.txt'): analyse(f, [list(map(float, l.split())) for l in open(os.path.join(H, f)) if l.strip() and l[0] != '#'])
