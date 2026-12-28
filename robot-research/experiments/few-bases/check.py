#!/usr/bin/env python3
"""check.py : checks the systems of round 25 without any library.  Exact for whole numbers, else to 1e-9.
For each: rays, orthogonal pairs, bases, most bases on one ray, colourable or not, and for how many rays the rest is colourable."""
import os, math
from itertools import combinations
HERE = os.path.dirname(os.path.abspath(__file__))

def colouring(n, E, B, out=-1):
    """a 0/1 colouring with one 1 in every base and no orthogonal 1s, without ray `out`; None if there is none"""
    N = [set() for _ in range(n)]
    for i, j in E: N[i].add(j); N[j].add(i)
    B = [b for b in B if out not in b]
    def go(ones, dead):
        best = None
        for b in B:
            if any(v in ones for v in b): continue
            free = [v for v in b if v not in dead]
            if best is None or len(free) < len(best): best = free
            if len(free) < 2: break
        if best is None: return ones
        for v in best:
            r = go(ones | {v}, dead | N[v])
            if r is not None: return r
            dead = dead | {v}
        return None
    return go(frozenset(), frozenset())

for f in ('flat66.txt', 'flat67.txt', 'no-altitudes-39.txt'):
    whole = 'no-' in f; V = [tuple(map(int if whole else float, l.split())) for l in open(os.path.join(HERE, f))]; n = len(V)
    dot = lambda a, b: sum(x * y for x, y in zip(a, b))
    E = [(i, j) for i, j in combinations(range(n), 2) if abs(dot(V[i], V[j])) <= (0 if whole else 1e-9)]; S = set(E)
    B = [(i, j, k) for i, j in E for k in range(j + 1, n) if (i, k) in S and (j, k) in S]
    print('%-20s %d rays, %d pairs, %d bases, at most %d on a ray; colourable: %s; colourable without one ray: %d of %d' % (
        f, n, len(E), len(B), max(sum(v in b for b in B) for v in range(n)), colouring(n, E, B) is not None, sum(colouring(n, E, B, v) is not None for v in range(n)), n), flush=True)
