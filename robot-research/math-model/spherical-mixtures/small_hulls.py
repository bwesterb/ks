"""Exact colouring polytopes for 084. Python 3 and a C++20 compiler."""
from collections import Counter
from itertools import product, combinations
from math import gcd
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'small-cuts'))
from boundary import triangles, choices, covered
from examples import integer_graph


def bits(m):
    return [i for i in range(m.bit_length()) if m >> i & 1]


def constraints(g, bases):
    """Output (indices with multiplicity, upper bound, name)."""
    n = len(g)
    for i, x in enumerate(g):
        for j in bits(x & ((1 << i)-1)):
            if not (x & g[j]):
                yield (i, j), 1, 'edge'
    for ring in combinations(range(n), 5):
        h = sum(1 << j for j in ring)
        if all((g[i] & h).bit_count() == 2 for i in ring):
            yield ring, 2, 'pentagon'
    for i, x in enumerate(g):
        for j in range(i):
            outputs = []
            for f in bases:
                if i in f or j in f:
                    continue
                q = [a for a in f if (x >> a | g[j] >> a) & 1]
                if len(q) == 2:
                    assert (x >> q[0] & 1) != (x >> q[1] & 1)
                    assert (g[j] >> q[0] & 1) != (g[j] >> q[1] & 1)
                    v, = set(f)-set(q)
                    outputs.append((v, f))
            if any(not set(f) & set(h) and g[v] >> w & 1
                   for (v, f), (w, h) in combinations(outputs, 2)):
                yield (i, j), 1, 'clifton'
        for f in bases:
            if i in f:
                continue
            groups = [bits(g[a] & x) for a in f]
            for row in product(*groups):
                if len(set(row)) == 3:
                    yield (i, i)+row, 2, 'plane'


def clip(vertices, terms, bound, equality, flag):
    """Clip by a half-space or slice by a hyperplane, in homogeneous coordinates."""
    h = [(v, m, bound*v[-1]-sum(v[j] for j in terms)) for v, m in vertices]
    out = [(v, m | flag) for v, m, d in h if d == 0]
    if not equality:
        out.extend((v, m) for v, m, d in h if d > 0)
    for v, m, x in h:
        if x <= 0:
            continue
        for w, q, y in h:
            if y >= 0:
                continue
            fixed = m & q
            # A third vertex in the common face excludes an edge.
            if any((fixed & ~k) == 0 for _, k, _ in h if k != m and k != q):
                continue
            r = [x*b-y*a for a, b in zip(v, w)]
            d = gcd(*r)
            out.append((tuple(z//d for z in r), fixed | flag))
    assert len({m for _, m in out}) == len(out)
    assert len({v for v, _ in out}) == len(out)
    return out


def hull(g):
    bases = [bits(h) for h in sorted(triangles(g))]
    t = len(bases)
    slots = sum(bases, [])
    vertices = []
    for s in product(range(3), repeat=t):
        v = tuple(int(j % 3 == s[j//3]) for j in range(3*t))+(1,)
        vertices.append((v, sum(1 << j for j in range(3*t) if v[j] == 0)))
    flag = 1 << (3*t)
    for j, k in enumerate(slots):
        i = slots.index(k)
        if j == i:
            continue
        # Replace j in its own basis equation by the first occurrence i.
        terms = [i]+[q for q in range(3*t) if j//3 == q//3 and j != q]
        vertices = clip(vertices, terms, 1, True, flag)
        flag <<= 1
    counts = Counter()
    for row, bound, tag in constraints(g, bases):
        counts[tag] += 1
        vertices = clip(vertices, [slots.index(i) for i in row], bound, False, flag)
        flag <<= 1
    cols = [slots.index(k) for k in range(len(g))]
    return counts, {tuple(v[j] for j in cols)+(v[-1],) for v, _ in vertices}


def sharp_examples():
    a, b = (1, 1, 1), (-1, 1, 1)
    c, d = (0, 1, 0), (0, 0, 1)
    u, v, w, q = (-1, 0, 1), (1, -1, 0), (-1, 0, -1), (1, 1, 0)
    ten = [a, b, c, d, q, w, v, u, (1, 1, -2), (-1, 1, -2)]
    eleven = [a, b, c, d, q, w, v, u, (1, 1, -2), (0, -1, 1), (2, 1, 1)]
    for rays in (ten, eleven):
        g = integer_graph(rays)
        n = len(g)
        assert set().union(*(set(bits(h)) for h in triangles(g))) == set(range(n))
        colourings = list(choices(g))
        assert any(s & 1 for s in colourings)
        assert not any((s & 3) == 3 for s in colourings)
        if n == 11:
            assert all(s >> 10 & 1 for s in colourings if s & 1)
        print(n, 'rays', len(triangles(g)), 'bases', len(colourings), 'colourings')


def main():
    count = Counter()
    totals = Counter()
    with tempfile.TemporaryDirectory() as work:
        for g in covered(Path(work), 10):
            n = len(g)
            c, vertices = hull(g)
            count[n] += 1
            if n <= 7:
                assert not c['pentagon']
            if n <= 9:
                assert not c['clifton']
            totals[n] += len(vertices)
            expected = {tuple(s >> k & 1 for k in range(n))+(1,) for s in choices(g)}
            assert vertices == expected
    assert count == {3:1, 5:1, 6:2, 7:2, 8:4, 9:11, 10:26}
    assert totals == {3:3, 5:5, 6:17, 7:17, 8:53, 9:198, 10:497}
    for n in sorted(count):
        print(n, count[n], totals[n])
    sharp_examples()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
