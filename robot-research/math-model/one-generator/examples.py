"""Common perpendiculars on the two exact configurations in 035."""
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parents[2]/'experiments'/'local-minimality'
ZERO = (0, 0)
CORE = {0, 3, 4, 6, 8, 10, 11, 14, 15, 16, 19, 20, 22}
FRAME = (15, 3, 0)
SEED = 8
PROGRAM = ((6, 8, 15), (20, 0, 8), (10, 0, 20), (11, 8, 20),
           (4, 11, 15), (14, 3, 11), (22, 6, 10), (16, 3, 14), (19, 4, 10))
TESTS = ((19, 16), (19, 22))


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c+2*b*d, a*d+b*c)


def dot(a, b):
    return tuple(map(sum, zip(*(mul(x, y) for x, y in zip(a, b)))))


def normal(a, b):
    def entry(i):
        j, k = (i+1) % 3, (i+2) % 3
        return tuple(x-y for x, y in zip(mul(a[j], b[k]), mul(a[k], b[j])))
    return tuple(map(entry, range(3)))


def parallel(u, v):
    return all(x == ZERO for x in normal(u, v))


def read(name):
    t, *data = (HERE/name).read_text().splitlines()
    assert int(t) == 2
    rays = []
    for row in data:
        a = tuple(map(int, row.split()))
        assert len(a) == 6 and any(a)
        rays.append(tuple(a[j:j+2] for j in (0, 2, 4)))
    assert not any(parallel(u, v) for u, v in combinations(rays, 2))
    g = [{j for j, v in enumerate(rays) if dot(u, v) == ZERO} for u in rays]
    return rays, g


def close(g, start):
    known = set(start)
    rules = []
    while True:
        todo = [(i, *sorted(r & known)[:2]) for i, r in enumerate(g)
                if i not in known and len(r & known) >= 2]
        if not todo:
            return rules
        known.update(i for i, _, _ in todo)
        rules.extend(todo)


def rebuild(rays, start, rules):
    result = {i:rays[i] for i in start}
    for i, j, k in rules:
        assert i not in result and j != k
        # The old coordinates represent the input lines exactly. Reuse
        # them once proportionality of the new normal has been proved.
        u = normal(result[j], result[k])
        assert any(z != ZERO for z in u) and parallel(u, rays[i])
        result[i] = rays[i]
    return result


def verify(name, k, number_of_bases):
    rays, g = read(name)
    vertices = set(range(len(rays)))
    bases = [b for b in combinations(sorted(vertices), 3)
             if all(i in g[j] for i, j in combinations(b, 2))]
    assert len(bases) == number_of_bases
    for b in bases:
        assert not close(g, b)
        if k == 2:
            assert all(len(close(g, b+(x,))) < len(g)-4 for x in vertices-set(b))
        interior = sorted(i for i, r in enumerate(g) if r.isdisjoint(b) and i not in b)
        for seeds in combinations(interior, k):
            rules = close(g, b+seeds)
            if len(rules) == len(g)-3-k:
                assert rebuild(rays, b+seeds, rules).keys() == vertices
                break
        else:
            raise AssertionError(b)
    print(name, len(bases), 'frames, cost', k)
    if name != 'ck31.txt':
        return
    assert rebuild(rays, FRAME+(SEED,), PROGRAM).keys() == CORE
    used = set(combinations(FRAME, 2)) | set(TESTS)
    for i, j, l in PROGRAM:
        used.update(((i, j), (i, l)))
    assert {tuple(sorted(e)) for e in used} == {
        (i, j) for i in CORE for j in CORE & g[i] if i < j}
    assert len(used) == 23
    tail = close(g, CORE)
    assert rebuild(rays, CORE, tail).keys() == vertices
    print('13-vertex core, 23 edges. Remaining instructions')
    for i, j, l in tail:
        print(i, 'from', j, l)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify('ck31.txt', 1, 17)
    verify('peres33.txt', 2, 16)
