"""Integral cycle-cover prices and exact pole cells for 051m."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'one-generator'))
from examples import dot, normal, read


def assignment(cost):
    """Minimum assignment. The returned dual is checked independently."""
    n = len(cost)
    u, v, p, prev = ([0]*(n+1) for _ in range(4))
    for k in range(1, n+1):
        p[0] = k
        j = 0
        mins = [10**9]*(n+1)
        used = [False]*(n+1)
        while p[j]:
            used[j] = True
            i = p[j]
            best = 10**9
            for b in range(1, n+1):
                if used[b]:
                    continue
                x = cost[i-1][b-1] - u[i] - v[b]
                if x < mins[b]:
                    mins[b], prev[b] = x, j
                if mins[b] < best:
                    best, next_j = mins[b], b
            for b in range(n+1):
                if used[b]:
                    u[p[b]] += best
                    v[b] -= best
                else:
                    mins[b] -= best
            j = next_j
        while j:
            p[j] = p[prev[j]]
            j = prev[j]
    assert sorted(p[1:]) == list(range(1, n+1))
    value = sum(cost[i-1][j-1] for j, i in enumerate(p[1:], 1))
    assert value == sum(u[1:]) + sum(v[1:])
    assert all(u[i+1]+v[j+1] <= x for i, row in enumerate(cost)
               for j, x in enumerate(row))
    return value


def minimum_price(demand, edges):
    """Triples (source, target, cost) with 0-based group indices."""
    n = len(demand)
    far = 2*n+1
    d = [[far]*n for _ in range(n)]
    for i in range(n):
        d[i][i] = 1
    for i, j, c in edges:
        assert c in (0, 1, 2)
        d[i][j] = min(d[i][j], c)
    # Positive-length walks only, including the unit return loops.
    for k in range(n):
        row = d[k]
        for r in d:
            h = r[k]
            if h == far:
                continue
            for j, t in enumerate(row):
                if h+t < r[j]:
                    r[j] = h+t
    assert all(d[i][i] == 1 for i in range(n))
    copies = [i for i, w in enumerate(demand) for _ in range(w)]
    # Cost of no assignment arc should ever replace a missing path.
    return assignment([[d[i][j] if d[i][j] < far else len(copies)+1
                        for j in copies] for i in copies])


def sign(t):
    a, b = t
    if not b:
        return (a > 0) - (a < 0)
    if a*b >= 0:
        return (b > 0) - (b < 0)
    return (1 if b > 0 else -1)*(1 if 2*b*b > a*a else -1)


def quadrants(rays, active, pole):
    for k in range(1000):
        u = normal(pole, ((1, 0), (k, 0), (k*k, 0)))
        v = normal(pole, u)
        colours = {}
        for i in active:
            s = sign(dot(rays[i], pole))
            a, b = s*sign(dot(rays[i], u)), s*sign(dot(rays[i], v))
            if not (a and b):
                break
            colours[i] = {(1, 1): 0, (-1, 1): 1, (-1, -1): 2, (1, -1): 3}[a, b]
        else:
            return colours
    raise AssertionError("failed to choose a generic origin")


def evaluate(rays, graph, bases, pole, vertex=None):
    horizontal = set() if vertex is None else graph[vertex]
    active = set(range(len(rays))) - horizontal - {vertex}
    colours = quadrants(rays, active, pole)
    group, ids = {}, {}
    for i in sorted(active):
        hs = graph[i] & horizontal
        assert len(hs) <= 1
        if hs:
            h, = hs
            j = min(hs | (graph[h] & horizontal))
        else:
            j = i
        group[i] = ids.setdefault(j, len(ids))
    weights = [[0]*4 for _ in ids]
    t = 0
    for base in bases:
        if all(i in active for i in base):
            t += 1
            for i in base:
                weights[group[i]][colours[i]] += 1
    demand = [sum(max(0, w[i]-w[i-1]) for i in range(4)) for w in weights]
    price = minimum_price(demand, ((group[i], group[j], (colours[j]-colours[i]) % 4 - 1)
                                   for i in active for j in graph[i] & active))
    assert price <= t-4
    return t, sum(demand), price

def chambers(rays):
    """One exact interior pole per antipodal pair of open chambers."""
    seen = set()
    for x, y in permutations(rays, 2):
        a = normal(x, y)
        b = normal(a, x)
        products = [[sign(dot(r, s)) for r in rays] for s in (a, b, x)]
        for t in (1, -1):
            for u in (1, -1):
                signs = tuple(i or t*j or u*k for i, j, k in zip(*products))
                opposite = tuple(-s for s in signs)
                if signs in seen or opposite in seen:
                    continue
                assert 0 not in signs
                seen.add(signs)
                h = 2
                while True:
                    p = tuple(tuple(h*h*i + h*t*j + u*k for i, j, k in zip(A, B, C))
                              for A, B, C in zip(a, b, x))
                    if tuple(sign(dot(r, p)) for r in rays) == signs:
                        yield p
                        break
                    h *= 2


def check(name):
    rays, g = read(name+'.txt')
    bs = [(x, y, z) for x in range(len(rays)) for y in g[x] if x < y
          for z in g[x] & g[y] if y < z]
    hist = Counter(evaluate(rays, g, bs, p)[2] for p in chambers(rays))
    actual = [evaluate(rays, g, bs, p, x) for x, p in enumerate(rays)]
    print(name, len(bs), sum(hist.values()), sorted(hist.items()), flush=True)
    print('Actual poles attaining equality (index, t, total demand)',
          [(i, t, c) for i, (t, c, k) in enumerate(actual) if k == t-4], flush=True)
    print('t=5', [(i, c, k) for i, (t, c, k) in enumerate(actual) if t == 5], flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    for name in ('ck31', 'peres33'):
        check(name)
