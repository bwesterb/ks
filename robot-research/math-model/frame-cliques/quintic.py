"""Sharpness for nine disjoint bases and three-base extension test, 057q."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

SLOTS = (
    '-0001.1.1',
    '0-1100.22',
    '01-201100',
    '012-1001.',
    '0122-01..',
    '.0122-010',
    '0.1110-01',
    '.001.10-1',
    '001..122-',
)
BASES = [range(i, i+3) for i in range(0, 27, 3)]


class K(tuple):
    """Integer polynomials in t reduced by t^5 = 1-t-t^2+2t^3-t^4."""
    def __new__(cls, coeffs):
        v = [coeffs] if isinstance(coeffs, int) else list(coeffs)
        while len(v) > 5:
            u = v.pop()
            v[-5] += u
            v[-4] -= u
            v[-3] -= u
            v[-2] += 2*u
            v[-1] -= u
        return tuple.__new__(cls, v + [0]*(5-len(v)))

    def __bool__(self):
        return any(self)

    def __add__(a, b):
        return K(x+y for x, y in zip(a, K(b)))

    __radd__ = __add__

    def __neg__(a):
        return K(-x for x in a)

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return (-a) + b

    def __mul__(a, b):
        c = [0]*9
        b = K(b)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    c[i+j] += x*y
        return K(c)

    __rmul__ = __mul__


t = K((0, 1))
G = ((1-t)*(1-t+t*t), t*(1-t), t*t*t)


def dot(u, v):
    return sum(u[i]*v[i]*G[i] for i in range(3))


def normal(u, v):
    return tuple((u[i-2]*v[i-1]-u[i-1]*v[i-2])*G[i-2]*G[i-1]
                 for i in range(3))


def graph():
    edges = {e for base in BASES for e in combinations(base, 2)}
    for i, j in combinations(range(9), 2):
        a, b = SLOTS[i][j], SLOTS[j][i]
        if a == '.':
            assert b == '.'
        else:
            edges.add((3*i+int(a), 3*j+int(b)))
    assert len(edges) == 27+30
    triangles = {u for u in combinations(range(27), 3)
                 if set(combinations(u, 2)) <= edges}
    assert triangles == set(map(tuple, BASES))
    return edges


def geometry(edges):
    # The metric and vectors of base 3 have been scaled by t^3 and t^2.
    v = {6: (0, 1, 0), 7: (0, 0, 1), 8: (1, 0, 0),
         9: (t*t, t*t, t-1), 10: (-t*t, t*t*t, t*(t-1)), 11: (0, 1, 1)}
    v = {i: tuple(map(K, ray)) for i, ray in v.items()}
    for i, a, b in [
        (0, 9, 6), (4, 7, 10), (14, 6, 10), (19, 7, 9),
        (3, 4, 0), (5, 4, 3), (13, 3, 14), (21, 6, 5),
        (22, 21, 10), (12, 13, 14), (16, 7, 22), (17, 16, 9),
        (18, 19, 21), (1, 12, 18), (2, 0, 1), (15, 3, 16),
        (20, 18, 19), (23, 21, 22), (26, 22, 19), (24, 26, 5),
        (25, 26, 24),
    ]:
        assert i not in v
        assert all(tuple(sorted((i, j))) in edges for j in (a, b))
        v[i] = normal(v[a], v[b])
    for i, j in combinations(range(27), 2):
        assert any(normal(v[i], v[j]))
        assert (not dot(v[i], v[j])) == ((i, j) in edges)
    return [v[i] for i in range(27)]


def masks(v):
    """Classify axes perpendicular to at least two old rays."""
    def mask(x):
        return sum(1 << j for j, u in enumerate(v) if not dot(x, u))

    old = list(map(mask, v))
    strong = {}
    for u, w in combinations(v, 2):
        x = normal(u, w)
        strong[mask(x)] = x
    assert len(set(old)) == 27 and set(old) <= strong.keys()
    assert len(strong) == 173
    external = sorted(strong.keys()-set(old))
    triples = [tuple(i for i in range(27) if a >> i & 1)
               for a in external if a.bit_count() >= 3]
    assert sorted(triples) == [(2, 5, 11), (4, 17, 26), (5, 14, 16)]
    labels = [0] + [1 << i for i in range(27)] + sorted(strong)
    index = {x: i for i, x in enumerate(labels)}
    fixed = {}

    def record(a, b, c, x, y, z):
        f = tuple(sorted(index[h] for h in (a, b, c)))
        assert len(set(f)) == 3
        fixed[f] = {index[a]: x, index[b]: y, index[c]: z}

    for a, b in combinations(sorted(strong), 2):
        x, y = strong[a], strong[b]
        if not dot(x, y):
            z = normal(x, y)
            record(a, b, mask(z), x, y, z)
    assert len(fixed) == 305

    # A strong axis and two weak axes with nonempty masks.
    pairs = {(i, j): dot(v[i], v[j]) for i, j in combinations(range(27), 2)}
    for a in external:
        x = strong[a]
        d, q = dot(x, x), [dot(u, x) for u in v]
        for (i, j), r in pairs.items():
            if q[i] and q[j] and d*r == q[i]*q[j]:
                y, z = normal(x, v[i]), normal(x, v[j])
                b, c = mask(y), mask(z)
                if b == 1 << i and c == 1 << j:
                    assert not dot(y, z)
                    record(a, b, c, x, y, z)
    assert len(fixed) == 314
    disjoint = Counter(tuple(sorted(labels[k].bit_count() for k in f))
                       for f in fixed if all(labels[k] not in old for k in f))
    assert disjoint == {(0, 2, 2): 33, (1, 1, 2): 9}

    # Remaining frames, possibly enlarging an empty mask to a singleton.
    other = list(combinations(range(1, 28), 3))
    other += [(i+1, i+1, index[a]) for i, a in enumerate(old)]
    other += [(0, i+1, index[a]) for a in external
              for i in range(27) if not a >> i & 1]
    assert len(other) == 6599
    return labels, fixed, other


def supports(edges, labels):
    adjacent = [sum(1 << (sum(e)-i) for e in edges if i in e) for i in range(27)]

    def choose(i, selected, excluded):
        if i == 9:
            yield selected
        else:
            for j in BASES[i]:
                if not excluded >> j & 1:
                    yield from choose(i+1, selected | (1 << j), excluded | adjacent[j])

    colorings = list(choose(0, 0, 0))
    assert len(colorings) == 307
    return [sum(1 << i for i, c in enumerate(colorings) if not c & a)
            for a in labels]


def minimal(P, frames):
    # A bit in at[a][i] means the i-th slot has support contained in P[a].
    at = [[sum(1 << j for j, f in enumerate(frames) if p & P[f[i]] == P[f[i]])
           for i in range(3)] for p in P]
    deleted = 0
    for j, f in enumerate(frames):
        x, y, z = (at[k] for k in f)
        smaller = (x[0]&y[1]&z[2] | x[0]&y[2]&z[1] | x[1]&y[0]&z[2] |
                   x[1]&y[2]&z[0] | x[2]&y[0]&z[1] | x[2]&y[1]&z[0])
        if smaller & ~(deleted | (1 << j)):
            deleted |= 1 << j
        else:
            yield f


def exceptions(P, frames):
    lines = [f'{len(P)} {len(frames)}']
    lines += [format(p, '0307b') for p in P]
    lines += [' '.join(map(str, f)) for f in frames]
    with TemporaryDirectory() as d:
        exe = Path(d)/'triples'
        source = Path(__file__).with_name('three_more.cpp')
        run(['g++', '-std=c++17', '-O3', source, '-o', exe], check=True)
        result = run([exe], input='\n'.join(lines)+'\n', text=True,
                     capture_output=True, check=True)
    for row in result.stdout.splitlines():
        i, j, k = map(int, row.split())
        yield frames[i], frames[j], frames[k]


def main():
    edges = graph()
    v = geometry(edges)
    labels, fixed, other = masks(v)
    print('Exact geometry. Axis labels', len(labels), 'fixed bases', len(fixed), flush=True)
    P = supports(edges, labels)
    remaining = list(minimal(P, other))
    assert len(remaining) == 3575
    print('Variable profiles', len(other), 'minimal', len(remaining), flush=True)
    counts = Counter()
    for a, b, c in exceptions(P, sorted(fixed)+remaining):
        assert all(f in fixed for f in (a, b, c))
        for i, j, k in product(a, b, c):
            if not (P[i] & P[j] & P[k]):
                continue
            x, y, z = fixed[a][i], fixed[b][j], fixed[c][k]
            if dot(x, y) and dot(y, z) and dot(z, x):
                counts[len({a, b, c})] += 1
                break
        else:
            raise AssertionError((a, b, c))
    assert sum(counts.values()) == 114 and counts[3] == 42
    print('All exceptional triples extend, by number of distinct frames', dict(counts))


if __name__ == '__main__':
    main()
