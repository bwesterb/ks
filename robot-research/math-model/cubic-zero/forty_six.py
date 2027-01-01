"""091t. Rational contraction and graph checks for the 46-ray example."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations

from seven_stars import I, interval, dot, scale


PARAMETERS = (F(35, 24), F(27, 22), F(3, 25), F(1, 2))
CENTER = tuple(F(x, 10**10) for x in
               (9667034407, 3772367447, -901595275,
                -5349906306, -6784317662, -2046079507))
RADIUS = F(1, 10**8)
PWIDTH = F(1, 10**12)
PATHS = ((1, 2, 3, 4, 5, 6), (4, 5, 6, 7, 0, 1, 2), (6, 7, 0, 1, 2, 3, 4))
SHARED = (5, 7, 3)


def box(center, width):
    return tuple(I(x-width, x+width) for x in center)


def geometry(params, z):
    a, b, p, q = params
    roots = ((a, 0), (-1/a, -b), (-1/a, (1+1/(a*a))/b))
    lines = [(1, p), (1, q)] + [(s, 1) for s in z[:4]] + [(1, s) for s in z[4:]]
    return roots, lines


@dataclass(frozen=True)
class Jet:
    value: I
    grad: tuple

    def __add__(x, y):
        return Jet(x.value+y.value, tuple(a+b for a, b in zip(x.grad, y.grad)))

    def __mul__(x, y):
        g = tuple(a*y.value+x.value*b for a, b in zip(x.grad, y.grad))
        return Jet(x.value*y.value, g)


def jet(x, i=-1):
    return Jet(interval(x), tuple(interval(int(i == j)) for j in range(6)))


def equations(params, z):
    roots, lines = geometry(params, [jet(x, i) for i, x in enumerate(z)])

    def product(a, b):
        def asjet(x):
            return x if isinstance(x, Jet) else jet(x)
        return asjet(a[0])*asjet(b[0]) + asjet(a[1])*asjet(b[1])

    def chain(i, path, j):
        a = roots[i]
        p, q = jet(1), jet(1)
        for k in path:
            w = lines[k]
            p = p*product(a, w)
            q = q*product(w, w)
            a = w
        return p*product(a, roots[j])+q

    rows = [chain(i, PATHS[i], i) for i in range(3)]
    for i, k in enumerate(SHARED):
        j = (i+1) % 3
        u = PATHS[i][:PATHS[i].index(k)+1]
        v = PATHS[j][:PATHS[j].index(k)]
        rows.append(chain(i, u+v[::-1], j))
    return rows


def inverse(a):
    rows = []
    for i, row in enumerate(a):
        assert all(g.lo == g.hi for g in row.grad)
        rows.append([g.lo for g in row.grad]+[F(i == j) for j in range(6)])
    for i in range(6):
        pivot = rows[i][i]
        assert pivot
        rows[i] = [v/pivot for v in rows[i]]
        for k in range(6):
            if k != i:
                rows[k] = [b-rows[k][i]*c for b, c in zip(rows[k], rows[i])]
    return [r[6:] for r in rows]


def magnitude(t):
    return max(abs(t.lo), abs(t.hi))


def contraction(params, z):
    mid = equations(tuple(map(interval, PARAMETERS)), tuple(map(interval, CENTER)))
    a = inverse(mid)
    residual = equations(params, tuple(map(interval, CENTER)))
    whole = equations(params, z)
    for i in range(6):
        e = dot(a[i], [r.value for r in residual])
        assert magnitude(e) < RADIUS/10
        bound = 0
        for j in range(6):
            t = dot(a[i], [r.grad[j] for r in whole])
            bound += magnitude(int(i == j)-t)
        assert bound < F(1, 100)


def graph(params, z):
    roots, lines = geometry(params, z)
    rays = {'X': (0, 0, 1)}
    edges = set()
    triples = set()

    def edge(a, b):
        edges.add(frozenset((a, b)))

    def frame(*r):
        triples.add(frozenset(r))
        for a, b in combinations(r, 2):
            edge(a, b)

    for j, (a, b) in enumerate(lines):
        rays[f'H{j}'] = (-b, a, 0)
        edge('X', f'H{j}')
    frame('R0', 'R1', 'R2')
    same = {}
    for i, k in enumerate(SHARED):
        a, b = sorted([i, (i+1) % 3])
        same[b, k] = a
    for i, path in enumerate(PATHS):
        v = roots[i]
        prev = f'R{i}'
        rays[prev] = (*v, 1)
        for j in path:
            w = lines[j]
            v = scale(w, dot(v, w)/dot(w, w))
            mate = scale(v, -1/dot(v, v))
            if (i, j) in same:
                p = same[i, j]
                left, right = f'M{p}{j}', f'L{p}{j}'
            else:
                left, right = f'L{i}{j}', f'M{i}{j}'
                rays[left] = (*v, 1)
                rays[right] = (*mate, 1)
            frame(f'H{j}', left, right)
            edge(prev, right)
            prev = left
        edge(prev, f'R{i}')

    for a, b in combinations(rays, 2):
        test = dot(rays[a], rays[b])
        if frozenset((a, b)) not in edges:
            assert test.hi < -F(1, 100) or test.lo > F(1, 100)
        else:
            assert test.lo <= 0 <= test.hi
    adj = {a: frozenset(b for b in rays if frozenset((a, b)) in edges)
           for a in rays}
    assert len(set(adj.values())) == len(rays)
    assert {frozenset((a, b, c)) for a, b, c in combinations(rays, 3)
            if a in adj[b] and b in adj[c] and c in adj[a]} == triples
    assert (len(rays), len(edges), len(triples)) == (46, 85, 18)
    print('rays', len(rays), 'pairs', len(edges), 'bases', len(triples))
    return adj, triples


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    params = box(PARAMETERS, PWIDTH)
    z = box(CENTER, RADIUS)
    contraction(params, z)
    graph(params, z)
