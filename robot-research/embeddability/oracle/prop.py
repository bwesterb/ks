#!/usr/bin/env python3
"""Parameter-free cross-product propagation (exact integer arithmetic).
Usage: prop.py < graphs (g6 or 'n m a-b ...')   prints  PROP/open  per graph"""
import sys
from math import gcd
sys.path.insert(0, '.')
from embed import parse

def norm(v):
    g = gcd(gcd(abs(v[0]), abs(v[1])), abs(v[2]))
    if g == 0: return None
    v = (v[0]//g, v[1]//g, v[2]//g)
    for c in v:
        if c:
            if c < 0: v = (-v[0], -v[1], -v[2])
            break
    return v
def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]

def propagate(n, adj, tri):
    """returns None or a set of vertices supporting a contradiction"""
    vec = {tri[0]: (1,0,0), tri[1]: (0,1,0), tri[2]: (0,0,1)}
    sup = {v: frozenset(tri) for v in tri}
    owner = {vec[v]: v for v in tri}
    queue = list(tri)
    cnt = [0]*n
    while queue:
        u = queue.pop(0)
        for v in adj[u]:
            if v in vec:
                if dot(vec[u], vec[v]) != 0:
                    return sup[u] | sup[v]
                continue
            ks = [w for w in adj[v] if w in vec]
            if len(ks) >= 2:
                a, b = ks[0], ks[1]
                x = norm(cross(vec[a], vec[b]))
                assert x is not None
                s = sup[a] | sup[b] | {v}
                if x in owner:
                    return s | sup[owner[x]]
                vec[v] = x; sup[v] = s; owner[x] = v
                for w in ks[2:]:
                    if dot(x, vec[w]) != 0:
                        return s | sup[w]
                queue.append(v)
    return None

def refute(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    best = None
    for a, b in edges:
        for c in adj[a] & adj[b]:
            if c > b and a < b:
                s = propagate(n, [sorted(x) for x in adj], (a, b, c))
                if s is not None and (best is None or len(s) < len(best)): best = s
    return best

if __name__ == '__main__':
    tot = hit = 0
    for line in sys.stdin:
        if not line.strip(): continue
        n, edges = parse(line)
        s = refute(n, edges)
        tot += 1; hit += s is not None
        print('PROP %d' % len(s) if s is not None else 'open', line.split()[-1] if not line[0].isdigit() else line.strip()[:20])
    print('total', tot, 'refuted', hit, file=sys.stderr)
