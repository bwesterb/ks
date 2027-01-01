"""108c. Formal completion, reduced incidence graph, and the matching test."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path

from geometry import cross, product

HERE = Path(__file__).resolve().parent


def inputs(path):
    with open(path) as stream:
        assert int(next(stream)) == 2
        rows = [tuple(map(int, row.split())) for row in stream if row.strip()]
    assert all(len(x) == 6 and not any(x[1::2]) for x in rows)
    return [x[::2] for x in rows]


def dot_graph(p):
    return [set(j for j, y in enumerate(p) if not product(x, y)) for x in p]


def split(g):
    b, e = [], []
    for i, mask in enumerate(g):
        for j in sorted(mask):
            if i >= j:
                continue
            z = mask & g[j]
            if z:
                k, = z
                if k > j:
                    b.append((i, j, k))
            else:
                e.append((i, j))
    return b, e


def adjacent(n, cliques):
    g = [set() for _ in range(n)]
    for c in cliques:
        for i, j in combinations(c, 2):
            assert i != j and j not in g[i]
            g[i].add(j)
            g[j].add(i)
    return g


def components(g, deleted=()):
    left = set(range(len(g))).difference(deleted)
    result = []
    while left:
        todo = [left.pop()]
        part = set(todo)
        while todo:
            add = left & g[todo.pop()]
            todo.extend(add)
            part.update(add)
            left.difference_update(add)
        result.append(part)
    return result


def cuts(g):
    return [p for p in combinations(range(len(g)), 2) if len(components(g, p)) > 1]


def suppress(g):
    """Keep lengths and interior labels of paths with degree-two interiors."""
    assert min(map(len, g)) >= 2
    keep = [x for x in range(len(g)) if len(g[x]) > 2]
    paths = {}
    seen = set(keep)
    for i, x in enumerate(keep):
        for y in g[x]:
            p = [x, y]
            while len(g[p[-1]]) == 2:
                z, = g[p[-1]] - {p[-2]}
                p.append(z)
            j = keep.index(p[-1])
            assert i != j
            if i < j:
                assert (i, j) not in paths
                paths[i, j] = p
                assert not seen.intersection(p[1:-1])
                seen.update(p[1:-1])
    assert len(seen) == len(g)
    return adjacent(len(keep), paths), keep, paths


def completion(g):
    b, e = split(g)
    sites = b+e
    assert min(map(len, g)) >= 3 and set().union(*map(set, b)) == set(range(len(g)))
    cliques = [[i for i, s in enumerate(sites) if x in s] for x in range(len(g))]
    full = adjacent(len(sites), cliques)
    incidence = adjacent(len(sites)+len(g),
                         [(i, len(sites)+x) for i, f in enumerate(sites) for x in f])
    return b, e, cliques, full, incidence


def match_count(b, e, cliques):
    """Count KS selections by choosing the large cliques and matching the rest."""
    large = sorted((c for c in cliques if len(c) >= 3), key=len, reverse=True)
    mask = [sum(1 << i for i in c) for c in large]
    small = [0]*(len(b)+len(e))
    for c in cliques:
        if len(c) == 2:
            i, j = c
            assert i < len(b)
            small[i] |= 1 << j
            small[j] |= 1 << i
    required = (1 << len(b))-1
    stats = Counter()

    @lru_cache(None)
    def match(left):
        need = left & required
        if not need:
            return 1
        i = min((i for i in range(len(b)) if (need >> i) & 1),
                key=lambda j: (small[j] & left).bit_count())
        allowed = small[i] & left
        total = 0
        while allowed:
            z = allowed & -allowed
            total += match(left ^ (1 << i) ^ z)
            allowed ^= z
        return total

    def choose(i, left):
        if i == len(large):
            stats['sets'] += 1
            return match(left)
        e = mask[i]
        total = choose(i+1, left)
        if e & left == e:
            total += choose(i+1, left ^ e)
        return total

    k = choose(0, (1 << len(small))-1)
    return k, stats['sets']


def direct_count(g, b):
    def visit(selected, forbidden):
        for f in b:
            if selected.isdisjoint(f):
                return sum(visit(selected | {x}, forbidden | g[x])
                           for x in f if x not in forbidden)
        return 1

    return visit(set(), set())


def check(g):
    b, e, cliques, full, incidence = completion(g)
    reduced, keep, paths = suppress(incidence)
    tags = Counter((int(j >= len(b))+int(i >= len(b)), len(p)-1)
                   for (i, j), p in paths.items())
    t = len(b)
    assert keep[:t] == list(range(t)) and all(x >= len(full) for x in keep[t:])
    assert set(tags) <= {(0, 2), (0, 4), (1, 1), (1, 3), (2, 2)}
    assert len(g) == len(keep)-t+tags[0, 2]+2*tags[0, 4]+tags[1, 3]
    assert len(e) == tags[0, 4]+tags[1, 3]+tags[2, 2]
    h, _, _ = suppress(full)
    colourings, choices = match_count(b, e, cliques)
    assert colourings == direct_count(g, b)
    print('bases', t, 'extra', len(e), 'original components',
          sorted(map(len, components(adjacent(t, [[i for i in c if i < t] for c in cliques])))))
    print('frame graph', len(full), 'degrees', sorted(Counter(map(len, full)).items()))
    print('reduced incidence graph', len(keep), 'edge types', sorted(tags.items()))
    print('pairs disconnecting the frame graph, smoothed frames, reduced incidence graph',
          *[len(cuts(q)) for q in (full, h, reduced)])
    print('compatible large-clique sets', choices, 'KS colourings', colourings)
    return e


def control(name, number):
    path = HERE.parent.parent/'experiments/interval-test'/(name+'.g6')
    row = path.read_bytes().splitlines()[number-1]
    n = row[0]-63
    assert n == 29
    pairs = ((i, j) for j in range(n) for i in range(j))
    print(name, number)
    return adjacent(n, [(i, j) for k, (i, j) in enumerate(pairs)
                        if (row[1+k//6]-63) >> (5-k % 6) & 1])


def main():
    p = inputs(HERE.parent.parent/'experiments/local-minimality/ck31.txt')
    g = dot_graph(p)
    e = check(g)
    normals = set()
    for i, j in e:
        w = cross(p[i], p[j])
        d = gcd(*w)*(1 if next(u for u in w if u) > 0 else -1)
        normals.add(tuple(u//d for u in w))
    print('new normals', len(normals), 'degrees into old',
          Counter(sum(product(x, y) == 0 for x in p) for y in normals),
          'pairs among new', sum(product(x, y) == 0 for x, y in combinations(normals, 2)))

    # Remove one basis ray and compare the two counts on every covered
    # subfamily meeting the degree condition after any single deletion.
    n = 0
    for i in range(len(p)):
        u = dot_graph(p[:i]+p[i+1:])
        if min(map(len, u)) < 3 or len(set().union(*map(set, split(u)[0]))) != len(u):
            continue
        b, f, cliques, _, _ = completion(u)
        val = match_count(b, f, cliques)[0]
        assert val == direct_count(u, b) > 0
        n += 1
    print('deletions with the degree and coverage conditions', n)
    for name, row in [('built', 4), ('built', 5), ('built', 6), ('eleven', 54)]:
        check(control(name, row))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
