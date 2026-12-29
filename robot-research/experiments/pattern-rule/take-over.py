"""take-over.py [ck31|peres33] : how often a base fails in a real system, four ways of counting, at random directions.
Round 35.  Needs numpy; a few seconds."""
import sys, os, math, numpy as np
from itertools import combinations
name = sys.argv[1] if len(sys.argv) > 1 else 'ck31'
L = [l for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../local-minimality', name + '.txt')) if l.strip()]
d = math.sqrt(int(L[0])); V = np.array([[a[i] + a[i + 1] * d for i in (0, 2, 4)] for a in (list(map(int, l.split())) for l in L[1:])], float)
V /= np.linalg.norm(V, axis=1)[:, None]; n = len(V); O = np.abs(V @ V.T) < 1e-9
T = [t for t in combinations(range(n), 3) if O[t[0], t[1]] and O[t[0], t[2]] and O[t[1], t[2]]]
B = [{i for i, t in enumerate(T) if v in t} for v in range(n)]
# neighbours of v that count: not those in a common base all of whose bases contain v
count = [[u for u in range(n) if O[u, v] and not (B[u] & B[v] and B[u] <= B[v])] for v in range(n)]
P = np.random.default_rng(2).normal(size=(20000, 3)); x = (P @ V.T) ** 2 / (P * P).sum(1)[:, None]
gap = np.array([x[:, list(t)].max(1) < .5 for t in T]); E = []
for t, e in zip(T, gap):
    e = e.copy()
    for v in t:
        W = [u for u in count[v] if u not in t]
        e &= x[:, W].max(1) > x[:, v] if W else False
    E.append(e)
E = np.array(E); m = E.sum(0); print(name, n, 'rays', len(T), 'bases; fewest failing bases at any direction:', m.min())
for t, a in (('every failure', gap), ('take-over', E), ('and half when two or more fail', E * np.where(m == 1, 1, .5)), ('equal shares', E / m)):
    print('%-32s sum %.3f   average per base %.4f   largest %.4f' % (t, a.mean(1).sum(), a.mean(), a.mean(1).max()))
