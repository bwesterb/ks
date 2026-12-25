#!/usr/bin/env python3
"""Collect the data behind the figures from the raw logs into data.json.

Only needed to refresh data.json: it reads ~/ks-results, which is not in the
repository, and needs the numpy of the tolerance runs.  The figures themselves
(make.py) need nothing but data.json and Python."""
import json, math, os, struct, sys
A = os.path.expanduser('~/ks-results/agents/')
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, '../../..')
sys.path[:0] = [A + 'p4']
import tree

def npy(path):
    """a float64 C-order .npy file as nested lists"""
    b = open(path, 'rb').read()
    n = struct.unpack('<H', b[8:10])[0]
    h = eval(b[10:10 + n]); assert h['descr'] == '<f8' and not h['fortran_order']
    sh = h['shape']; k = math.prod(sh)
    x = list(struct.unpack('<%dd' % k, b[10 + n:10 + n + 8 * k]))
    for d in reversed(sh[1:]):
        x = [x[i:i + d] for i in range(0, len(x), d)]
    return x

def g6(s):
    d = [ord(c) - 63 for c in s.strip()]
    n = d[0]; bits = [(x >> k) & 1 for x in d[1:] for k in range(5, -1, -1)]
    pairs = [(i, j) for j in range(n) for i in range(j)]
    return n, [p for p, b in zip(pairs, bits) if b]

out = {}
r4 = lambda m: [[[round(x, 5) for x in r] for r in b] for b in m]
out['covers'] = {T: r4(npy(A + 'cover2/pol_t0.5_A%s.npy' % f))
                 for T, f in ((10, '10_B0_s2'), (11, '11_B0_s1'), (12, '12_B0_s2'))}

# tolerance of the candidates; the b files continue the first run
eps = {}
for name, files in {'25': ['e25'], '26': ['e26', 'e26b'], '27': ['e27', 'e27b']}.items():
    eps[name] = [float(l.split()[3]) for f in files for l in open(A + 'tolerance/%s.txt' % f)]
sym = [l.split() for l in open(A + 'tolerance/esym.txt')]
for n in ('28', '30'):
    eps['sym' + n] = [float(l[3]) for l in sym if l[1] == n]
out['eps'] = {k: sorted(v) for k, v in eps.items()}

# the near miss on 30 rays
L = sorted(sym, key=lambda l: float(l[3]))
n, E = g6(L[0][4])
out['nearmiss'] = {'g6': L[0][4], 'eps': float(L[0][3]), 'edges': E,
                   'rays': [[round(x, 6) for x in r] for r in npy(A + 'nearmiss/U0.npy')]}

# Peres: centre of each half-turn in the tree of SO(3) over Q_2(sqrt 2)
T = tree.Tree(); P = []
for l in open(REPO + '/robot-research/experiments/local-minimality/peres33.txt').read().split('\n')[1:]:
    if l.strip():
        a = list(map(int, l.split())); u = tree.vec(tuple(zip(a[::2], a[1::2])))
        (kind, at), _ = T.centre(u)
        P.append({'ray': a, 'norm': int(tree.dot(u, u).a), 'kind': kind, 'at': at})
used = {v for p in P for v in (p['at'] if p['kind'] == 'e' else [p['at']])}
out['tree'] = {'rays': P, 'parent': {v: T.parent[v] for v in used}}

# the parity proof mod 3 on 19 vertices (topo/more.py)
g = [l.strip() for l in open(REPO + '/graphs/candidates.g6')][11]
n, E = g6(g); adj = [{a + b - v for a, b in E if v in (a, b)} for v in range(n)]
tri = [(a, b, c) for a, b in E for c in sorted(adj[a] & adj[b]) if c > b]
def weights(y):
    """weights mod 3 on the bases: 0 at every vertex, not 0 in total"""
    done = [v for v in range(n) if all(v not in t for t in tri[len(y):])]
    if any(sum(w for w, t in zip(y, tri) if v in t) % 3 for v in done): return None
    if len(y) == len(tri): return y if sum(y) % 3 else None
    return next(filter(None, (weights(y + [w]) for w in (1, 2, 0))), None)
y = weights([])
assert n == 19 and len(tri) == 13 and sorted(y) == [1] * 6 + [2] * 7
out['mod3'] = {'g6': g, 'triangles': tri, 'weights': y}

# order 28: CPU seconds of the timed structures by number of bases, and whether they finished
o28 = {'11': [], '12': [], '13': []}
for l in open(os.path.expanduser('~/ks-results/order28/timing/times.txt')):
    w = l.split(); o28[w[0][:2]].append([round(float(w[3][4:]), 2), int(w[1] == 'rc=0')])
out['order28'] = {k: sorted(v) for k, v in o28.items()}

json.dump(out, open(HERE + '/data.json', 'w'), separators=(',', ':'))
print({k: len(v) for k, v in out['eps'].items()}, out['nearmiss']['eps'], os.path.getsize(HERE + '/data.json'))
