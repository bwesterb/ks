"""Finite checks for 049c. Only integer coordinates are needed."""
from itertools import combinations
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
CHECK = runpy.run_path(str(ROOT/'math-model/skeleton-general/forts.py'))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))


def read(path):
    data = (ROOT/'experiments'/path).read_text().splitlines()
    return [tuple(map(int, row.split())) for row in data if row and row[0] != '#']


def graph(v):
    assert all(len(x) == 3 and any(x) for x in v)
    assert all(any(cross(x, y)) for x, y in combinations(v, 2))
    return CHECK['graph'](len(v), [(i, j) for i, j in combinations(range(len(v)), 2)
                                   if dot(v[i], v[j]) == 0])


def anchor(v):
    for i in range(3):
        assert tuple(int(k == i) for k in range(3)) in v
        for j in range(i):
            assert tuple(int(k in [i, j]) for k in range(3)) in v


def pair():
    p = read('forced-rays/always-1-on-25.txt')
    assert len(p) == 25 and p[16] == (1, 0, 0)
    anchor(p)
    assert (1, -1, 0) in p
    g = graph(p)
    CHECK['forced'](g, 16, 1)
    # Pick a rational generic pole (0,3/5,4/5) and a frame around it.
    a, b, d = (0, 3, 4), (5, 0, 0), (0, 4, -3)
    for t in range(2, 200):
        c, s, h = 1-t*t, 2*t, 1+t*t
        q = [tuple(h*x*A + (c*y-s*z)*B + (s*y+c*z)*D
                   for A, B, D in zip(a, b, d)) for x, y, z in p]
        if not all(any(cross(x, y)) for x in q for y in p):
            continue
        if [(i, j) for i, x in enumerate(p) for j, y in enumerate(q)
                if dot(x, y) == 0] != [(16, 16)]:
            continue
        full = graph(p+q)
        CHECK['critical'](full)
        print("50 rays, parameter", t, "bases", len(CHECK['bases'](full)))
        return
    raise AssertionError("No compatible placement")


def motion():
    v = read('rigidity/moving36-whole.txt')
    g = graph(v)
    CHECK['critical'](g)
    mobile = {27, 29, 30, 31, 34, 35}
    anchor([x for i, x in enumerate(v) if i not in mobile])
    edges = {(i, j) for i, j in combinations(range(36), 2)
             if g[i] >> j & 1 and (i in mobile or j in mobile)}
    t1 = [27, 31, 34]
    t2 = [30, 35, 29]
    must = {(26, 27), (31, 32), (26, 30), (5, 35), (29, 34)}
    assert edges == must | set(combinations(t1, 2)) | set(combinations(sorted(t2), 2))

    def triple(a, b, j):
        x = (a, -2*a-b, b)
        y = cross(v[j], x)
        return x, y, cross(x, y)

    for t, w in [(t1, triple(4, 5, 32)), (t2, triple(-8, 5, 5))]:
        for i, ray in zip(t, w):
            assert any(ray) and not any(cross(v[i], ray))
    # A polynomial of bidegree at most (2,2) is fixed on a 3x3 grid.
    for s in range(-1, 2):
        for t in range(-1, 2):
            z, w = triple(t, 1, 32)[2], triple(s, 1, 5)[2]
            assert dot(z, w) == ((15*t*t-4*t+2)*s*s + (21*t*t+16*t+4)*s
                                 + 12*t*t+14*t+8)
    print("36 rays, bases", len(CHECK['bases'](g)), "moving edges", len(edges))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    pair()
    motion()
