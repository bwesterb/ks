"""060j. Ordered octant tests and two examples, using only integers."""
from itertools import combinations, permutations, product
from collections import Counter

LABELS = range(4)
PAIRS = tuple(combinations(LABELS, 2))


def rows(missing, a, b, limit):
    left = [i for i, t in enumerate(missing) if t == a]
    right = [i for i, t in enumerate(missing) if t == b]
    middle = [i for i, t in enumerate(missing) if t not in (a, b)]
    for k in range(min(limit-1, len(middle)) + 1):
        for x, y, z in product(left, right, permutations(middle, k)):
            path = (x,) + z + (y,)
            yield tuple(((i, b), (j, a)) for i, j in zip(path, path[1:]))


def patterns(missing, budget):
    choices = [tuple(rows(missing, a, b, budget-5)) for a, b in PAIRS]

    def visit(paths, used):
        if len(paths) == len(PAIRS):
            yield paths
            return
        for row in choices[len(paths)]:
            if len(used) + len(row) + 5 - len(paths) > budget:
                break
            edges = {tuple(sorted((i, j))) for (i, _), (j, _) in row}
            if edges.isdisjoint(used):
                yield from visit(paths + (row,), used | edges)
    yield from visit((), set())


def forest(missing, paths):
    component = list(range(len(missing)))
    for row in paths:
        if len(row) == 1:
            ((i, _), (j, _)), = row
            a, b = component[i], component[j]
            if a == b:
                return False
            component = [a if k == b else k for k in component]
    return True


def ordered(missing, paths):
    slots = [(i, t) for i, m in enumerate(missing) for t in LABELS if t != m]
    edges = [e for row in paths for e in row]
    edges += [(p, q) for p, q in combinations(slots, 2) if p[0] == q[0]]
    for a, b, c in permutations((1, 2, 3)):
        if a > c:
            continue
        successor = {0:a, a:b, b:c, c:0}
        out = {p:set() for p in slots}
        for p, q in edges:
            if q[1] == successor[p[1]]:
                out[p].add(q)
            if p[1] == successor[q[1]]:
                out[q].add(p)
        alive = set(slots)
        while alive:
            keep = {p for p in alive if not out[p].isdisjoint(alive)}
            if keep == alive:
                return False
            alive = keep
    return True


def check_six():
    for missing in [(0, 0, 1, 1, 2, 3), (0, 0, 0, 1, 2, 3)]:
        cnt = Counter()
        for paths in patterns(missing, 7):
            k = sum(map(len, paths))
            cnt[k, 'raw'] += 1
            if forest(missing, paths):
                cnt[k, 'tree'] += 1
                if ordered(missing, paths):
                    cnt[k, 'ordered'] += 1
        print(missing, cnt)
        assert not cnt[6, 'tree'] and not cnt[7, 'ordered']


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[i-2]*y[i-1] - x[i-1]*y[i-2] for i in range(3))


def label(x):
    assert all(x)
    return next((i+1 for i, t in enumerate(x)
                 if all(i == j or t*x[j] < 0 for j in range(3))), 0)


def rotate(x):
    return x[-1:] + x[:-1]


def verify(bases, missing, paths, picked=None):
    assert tuple(sorted(tuple(sorted((missing[p[0][0][0]], missing[p[-1][1][0]])))
                        for p in paths)) == PAIRS
    rays = {}
    for i, basis in enumerate(bases):
        assert sorted(map(label, basis)) == [a for a in LABELS if a != missing[i]]
        assert all(dot(x, y) == 0 for x, y in combinations(basis, 2))
        for x in basis:
            rays[i, label(x)] = x
    assert all(any(cross(x, y)) for x, y in combinations(rays.values(), 2))
    for row in paths:
        a, b = missing[row[0][0][0]], missing[row[-1][1][0]]
        assert row in rows(missing, a, b, len(row))
        assert all(dot(rays[x], rays[y]) == 0 for x, y in row)
    edges = {frozenset((p, q)) for p, q in combinations(rays, 2)
             if dot(rays[p], rays[q]) == 0}
    bases_all = [t for t in combinations(rays, 3)
                 if all(frozenset(e) in edges for e in combinations(t, 2))]
    if picked:
        selected = set(enumerate(picked))
        assert all(len(selected.intersection(e)) <= 1 for e in edges)
        assert all(len(selected.intersection(t)) == 1 for t in bases_all)
    return len(edges), len(bases_all)


def six_example():
    u = ((-165, 13, 12), (-773, 3, -10632), (246, 3138, -17))
    f = ((2, 6, 21), (138, -67, 6), (3, 6, -2))
    bases = [tuple(fn(x) for x in t) for t in (u, f)
             for fn in (lambda x: x, rotate, lambda x: rotate(rotate(x)))]
    missing = (0, 0, 0, 1, 2, 3)
    paths = []
    for i in range(3):
        j, k = (i+1)%3, (i+2)%3
        paths.append((((i, i+1), (i+3, 0)),))
        paths.append((((i+3, j+1), (j, i+1)),
                      ((j, j+1), (k+3, i+1)),
                      ((k+3, j+1), (j+3, i+1))))
    assert verify(bases, missing, paths, (1, 2, 1, 2, 1, 0)) == (30, 7)


def seven_example():
    # The first four bases miss 0,1,2,3 in that order.
    missing = (0, 1, 2, 3, 2, 3, 3)
    bases = [((-1, 2, 2), (2, -1, 2), (2, 2, -1))]
    paths = []
    for i, (a, b) in enumerate(PAIRS, start=1):
        x, = (v for v in bases[a] if label(v) == b)
        r = (a ^ b)-1
        order = (r, (r+1)%3, (r+2)%3)
        p, q, t = [abs(x[j]) for j in order]
        h, k, l = q + t*i, p, p*i
        y = (-h, k, l)
        d = h+1
        z = (d*l, -k*l, h*d+k*k)
        def undo(v):
            return tuple(v[order.index(j)] * (-1 if b == j+1 else 1)
                         for j in range(3))
        bases.append(tuple(map(undo, (y, z, cross(y, z)))))
        paths.append((((a, b), (i, a)),))
    assert verify(bases, missing, paths) == (27, 7)


if __name__ == '__main__':
    check_six()
    six_example()
    seven_example()
    print('both examples passed')
