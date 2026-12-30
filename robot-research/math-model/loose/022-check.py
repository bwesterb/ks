"""Classify flat systems of required bases with at most thirteen shared rays.

Python 3 standard library. Run with assertions enabled.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import random
import runpy

here = Path(__file__).resolve().parent
data = runpy.run_path(str(here.parent / 'flat-data' / 'check.py'))
canon, bits, connected, graphs = (data[key] for key in ('canon', 'bits', 'connected', 'graphs'))


def edges(g):
    return [(v, w) for v, row in enumerate(g) for w in bits(row) if v < w]


@lru_cache(None)
def core(g):
    vs = list(range(len(g)))
    while True:
        mask = sum(1 << v for v in vs)
        new = [v for v in vs if (g[v] & mask).bit_count() >= 2]
        if new == vs:
            break
        vs = new
    if not vs:
        return ()
    return canon(tuple(sum(1 << j for j, w in enumerate(vs) if g[v] >> w & 1)
                       for v in vs))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def cross(x, y):
    a, b, c = x
    p, q, r = y
    return (b*r - c*q, c*p - a*r, a*q - b*p)


def faithful(g, coords):
    # Shared rays are indexed by edges. Degree-two vertices require a private ray.
    assert sorted(coords) == edges(g)
    vectors = dict(coords)
    for i, adj in enumerate(g):
        if adj.bit_count() == 2:
            vectors[(i,)] = cross(*(coords[tuple(sorted((i, j)))] for j in bits(adj)))
    if any(not any(v) for v in vectors.values()):
        return False
    for (a, x), (b, y) in combinations(vectors.items(), 2):
        if not any(cross(x, y)):
            return False
        if bool(set(a) & set(b)) != (dot(x, y) == 0):
            return False
    return True


def greedy(g):
    # Delete a ray with at most two remaining neighbours, then reverse.
    remaining = set(edges(g))
    seq = []
    while remaining:
        deg = Counter(v for pair in remaining for v in pair)
        pair = min(remaining, key=lambda p: (deg[p[0]] + deg[p[1]], p))
        if deg[pair[0]] + deg[pair[1]] > 4:
            return False
        remaining.remove(pair)
        seq.append(pair)
    for seed in range(10):
        rng = random.Random(seed)

        def sample():
            return tuple(rng.randint(-9, 9) for _ in range(3))

        coords = {}
        for pair in reversed(seq):
            prev = [v for p, v in coords.items() if set(pair) & set(p)]
            if not prev:
                coords[pair] = sample()
            else:
                coords[pair] = cross(prev[0], prev[1] if len(prev) > 1 else sample())
        if faithful(g, coords):
            return True
    return False


class Poly:
    """Z[a,b], also used for the quadratic integers after setting a²=11."""
    quadratic = False

    def __init__(self, value):
        if isinstance(value, Poly):
            self.terms = value.terms
        elif isinstance(value, int):
            self.terms = {(0, 0): value} if value else {}
        else:
            self.terms = {p: n for p, n in value.items() if n}

    def __add__(self, other):
        d = Counter(self.terms)
        d.update(Poly(other).terms)
        return Poly(d)

    __radd__ = __add__

    def __sub__(self, other):
        return self + Poly(other)*(-1)

    def __rsub__(self, other):
        return Poly(other) - self

    def __mul__(self, other):
        d = Counter()
        for (i, j), n in self.terms.items():
            for (p, q), m in Poly(other).terms.items():
                if self.quadratic:
                    assert j == q == 0
                    d[(i+p) % 2, 0] += n*m*11**((i+p)//2)
                else:
                    d[i+p, j+q] += n*m
        return Poly(d)

    __rmul__ = __mul__

    def __eq__(self, other):
        return self.terms == Poly(other).terms

    def __bool__(self):
        return bool(self.terms)


# Entries of a graph are adjacency bitmasks, one per base.
# The list after each graph is an ordering of its lexicographically indexed edges.
obstructions = {
    (192, 160, 80, 48, 140, 74, 37, 19):
        [0,5,9,1,4,8,3,2,6,7],
    (768, 640, 320, 48, 392, 584, 164, 82, 21, 35):
        [0,5,9,4,6,8,12,2,10,7,11,1,3],
    (768, 640, 320, 160, 608, 280, 148, 74, 37, 19):
        [0,5,11,1,6,8,10,3,9,4,12,2,7],
    (768, 640, 320, 192, 416, 592, 44, 26, 21, 35):
        [0,5,10,1,8,9,12,3,2,7,11,4,6],
}


def impossible(g, order):
    es = edges(g)
    assert sorted(order) == list(range(len(es)))
    axes = [(1,0,0), (0,1,0), (0,0,1)]
    params = [Poly({(1,0): 1}), Poly({(0,1): 1})]
    coords = {}
    for i, u in enumerate(order):
        prev = [coords[v] for v in coords if set(es[u]) & set(es[v])]
        if i < 3:
            assert len(prev) == i
            coords[u] = axes[i]
        elif i < 5:
            assert len(prev) == 1 and prev[0] in axes
            a = params[i-3]
            coords[u] = [(0,1,a), (1,0,-1*a), (1,a,0)][axes.index(prev[0])]
        else:
            assert len(prev) == 2 + int(i == len(es)-1)
            coords[u] = cross(prev[0], prev[1])
            if len(prev) == 3:
                poly = dot(coords[u], prev[2]).terms
                # One parity class, all coefficients positive. a,b are nonzero.
                assert poly and min(poly.values()) > 0
                assert len({(i % 2, j % 2) for i, j in poly}) == 1


def full_rank(g, coords):
    # Jacobian in raw Cartesian coordinates of the shared rays, reduced
    # modulo a prime. Send sqrt(11) to the indicated root in the finite field.
    pairs = edges(g)
    n = len(pairs)
    for p in (7, 19, 23, 31, 37, 43, 47, 53, 59, 61, 67, 71, 73):
        for root in range(p):
            if (root*root - 11) % p:
                continue

            def reduce(x):
                return sum(c * root**i for (i, j), c in Poly(x).terms.items()) % p

            pivots = {}
            rows = 0
            for i, j in combinations(range(n), 2):
                if not set(pairs[i]) & set(pairs[j]):
                    continue
                rows += 1
                row = [0] * (3*n)
                row[3*i:3*i+3] = map(reduce, coords[pairs[j]])
                row[3*j:3*j+3] = map(reduce, coords[pairs[i]])
                for k in range(len(row)):
                    a = row[k]
                    if not a:
                        continue
                    if k not in pivots:
                        pivots[k] = [t * pow(a, -1, p) % p for t in row]
                        break
                    row = [(t - a*y) % p for t, y in zip(row, pivots[k])]
            if len(pivots) == rows:
                return True
    return False


def explicit():
    rows = {
        (384,320,192,288,160,88,38,21,11):
            [(1,0,3),(3,10,-1),(2,5,-4),(7,-2,1),(2,0,1),(0,1,0),
             (22,10,1),(4,-5,-38),(2,-5,6),(3,0,-1),(1,-2,-2)],
        (640,320,528,288,388,584,162,81,26,37):
            [(1,0,2),(2,1,-1),(2,5,4),(5,2,-5),(1,0,-1),(1,-1,1),
             (4,1,-1),(1,-5,-1),(0,1,0),(1,0,1),(1,-2,2),(0,1,1),(2,0,-1)],
    }
    Poly.quadratic = True
    t = 1 - Poly({(1,0): 1})
    rows[(768,640,384,576,320,192,56,38,21,11)] = [
        (t,5,2*t),(t,-2,-1),(-2,-1,t),(5,2*t,t),(2*t,t,5),(-1,t,-2),
        (1,0,0),(0,1,-2),(0,1,0),(-2,0,1),(0,0,1),(1,-2,0)]
    for g, arr in rows.items():
        assert faithful(g, dict(zip(edges(g), arr)))
        assert full_rank(g, dict(zip(edges(g), arr)))
    Poly.quadratic = False
    return set(rows)


def classify():
    for g, order in obstructions.items():
        impossible(g, order)
        # No thirteen-edge obstruction contains the ten-edge obstruction.
        if len(order) == 13:
            for removed in combinations(edges(g), 3):
                h = list(g)
                for v, w in removed:
                    h[v] ^= 1 << w
                    h[w] ^= 1 << v
                assert core(tuple(h)) not in obstructions
    special = explicit()
    bad = set(obstructions)
    for e in range(5, 14):
        gs = [g for g in connected(e) if all(x.bit_count() >= 2 for x in g)]
        assert all(g in gs for g in bad | special if len(edges(g)) == e)
        for g in gs:
            if g in bad or g in special:
                continue
            # A larger core can contain the eight-base obstruction.
            def deletes_to_bad():
                for v, w in edges(g):
                    h = list(g)
                    h[v] ^= 1 << w
                    h[w] ^= 1 << v
                    if core(tuple(h)) in bad:
                        return True
                return False
            if greedy(g):
                continue
            assert deletes_to_bad(), g
            bad.add(g)
        assert all(sum(x.bit_count() == 2 for x in g) >= 4 or g in bad for g in gs)
        print(e, 'edges:', len(gs), 'connected cores,', len(bad.intersection(gs)), 'impossible')
    return bad


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    bad = classify()
    minimum = [0]
    for w in range(1, 14):
        minimum.append(min(len(g) + minimum[w-e] for e in range(1, w+1)
                           for g in connected(e) if core(g) not in bad))
    print("Minimum non-isolated bases by shared rays:", minimum)
    for n in (29, 30):
        for t in (11, 12, 13, 14):
            all_graphs = list(graphs(t, 3*t-n))
            rejected = [g for g in all_graphs if any(core(h) in bad for h in g)]
            loose = Counter(g.count((0,)) for g in rejected)
            print(n, 'rays,', t, 'bases:', len(rejected), 'of', len(all_graphs),
                  'impossible, by loose count:', dict(sorted(loose.items())))
            if n == 29 and t == 13:
                lines = (here.parent/'flat-data'/'flat13.txt').read_text().splitlines()
                ids = [i for i, s in enumerate(lines, 1)
                       if any(core(h) in bad for h in data['read'](s, t, n))]
                assert ids == [92]
