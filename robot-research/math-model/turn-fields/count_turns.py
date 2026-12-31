"""Exact values at the place over 2 for the three systems of 060c."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'holonomy'))
from pentagons import read, mul, product, seeds


def analyse(name):
    if name == 'cubic':
        rays = [v[-i:]+v[:-i] for v in seeds.values() for i in range(3)]
        multiply = product
    else:
        rays = read(name + '.txt')[0]
        multiply = mul
    n = len(rays)

    def dot(u, v):
        return tuple(map(sum, zip(*(multiply(a, b) for a, b in zip(u, v)))))

    def val(q):
        # Polynomial at the h-th root of 2. Different terms have
        # different valuations modulo h, with v(2) normalized to h.
        h = len(q)
        return min(i + h*((j & -j).bit_length()-1)
                   for i, j in enumerate(q) if j)

    def integral(i, j):
        x = dot(rays[i], rays[j])
        y = dot(rays[i], rays[i])
        z = dot(rays[j], rays[j])
        return not any(x) or 2*val(x) >= val(y)+val(z)

    g = [{j for j, y in enumerate(rays) if not any(dot(x, y))} for x in rays]
    frames = sorted({tuple(sorted({i, j} | (g[i] & g[j])))
                     for i in range(n) for j in g[i]})
    T = sum(len(a) == 3 for a in frames)
    E = len(frames)-T
    delta, turns = [], []
    for i in range(n):
        w = [next(j for j in a if j != i) for a in frames if i in a]
        classes = []
        for j in w:
            c = next((x for x in classes if integral(x[0], j)), None)
            if c is None:
                classes.append([j])
            else:
                c.append(j)
        delta.append(len(w)-len(classes))
        turns.append(sum(len(x)*(len(x)-1)//2 for x in classes))
        assert turns[-1] == sum(integral(*q) for q in combinations(w, 2))

    D = sum(delta)
    t = n+T+E-(3*T+2*E-D)
    assert t > max(sum(delta[i] for i in a) for a in frames)
    print(name, n, T, E, D, t, sum(turns), sorted(Counter(delta).items()))


if __name__ == '__main__':
    for name in ('ck31', 'peres33', 'cubic'):
        analyse(name)
