"""Verify the finite graph bounds and angular arithmetic of 034b.

Python 3.10+, standard library only. Does not read KS search data.
"""
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path

from check import A, F, G, S, UNITS
from enclosures import cos, interval, pi, sqrt


path = Path(__file__).resolve().parents[1]/'flat-data/check.py'
spec = spec_from_file_location('flat_graphs', path)
flat = module_from_spec(spec)
spec.loader.exec_module(flat)
bits, canon = flat.bits, flat.canon

EDGES = [0, 0, 1, 3, 4, 6, 7, 9, 11, 13, 16, 18, 21]
COUNT = [1, 1, 2, 4, 8, 18, 44, 117, 351, 1230, 36, 11, 3]
C = 39710


def edges(g):
    return sum(mask.bit_count() for mask in g)//2


def children(g, threshold):
    """Adjoin a vertex of minimum degree k whose neighbours have no common neighbours."""
    i = len(g)
    m = edges(g)
    deg = [mask.bit_count() for mask in g]
    for k in range(max(0, threshold-m), i+1):
        if k*(i+1) > 2*(m+k) or any(d < k-1 for d in deg):
            continue
        required = [v for v, d in enumerate(deg) if d == k-1]
        if len(required) > k:
            continue
        optional = [v for v, d in enumerate(deg) if d >= k]
        for chosen in combinations(optional, k-len(required)):
            vs = required + list(chosen)
            if any(g[x] & g[y] for x, y in combinations(vs, 2)):
                continue
            h = list(g)
            for v in vs:
                h[v] |= 1 << i
            h.append(sum(1 << v for v in vs))
            yield canon(tuple(h)) if k else tuple(h)


def completed(g):
    """Triangles and a maximum matching among edges in no triangle."""
    rest = [sum(1 << j for j in bits(g[i]) if not g[i] & g[j]) for i in range(len(g))]
    assert (edges(g)-edges(rest)) % 3 == 0
    triples = (edges(g)-edges(rest))//3

    @cache
    def matching(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length()-1
        mask ^= 1 << i
        result = matching(mask)
        for j in bits(rest[i] & mask):
            result = max(result, 1+matching(mask ^ (1 << j)))
        return result

    return triples, matching((1 << len(g))-1)


def small_graphs():
    graphs = {()}
    for d in range(1, 13):
        threshold = 0 if d <= 9 else 3*d-15
        graphs = {h for g in graphs for h in children(g, threshold)}
        assert len(graphs) == COUNT[d]
        assert max(map(edges, graphs)) == EDGES[d]
        print(d, 'vertices, at least', threshold, 'edges:', len(graphs), 'graphs, max', EDGES[d])
        if 3 <= d <= 9:
            for g in graphs:
                a, b = completed(g)
                assert a+b <= d-2
                if a+b == d-2:
                    assert d <= 6 and edges(g) <= d
                    if d > 3:
                        assert min(m.bit_count() for m in g) <= 1
                    if d >= 5:
                        assert (a, b) == (1, d-3)


def angular():
    # H(t) = F(1,t). At z=2/(2+t), compute slope and intercept.
    for i, j, slope, intercept in [(5, 7, 100, 60), (1, 2, 31, None)]:
        z = interval(i)/j
        u = cos(pi*z/4)
        p = u/sqrt(1+u*u)
        grad = (G(i,j)-z*p)/2
        offset = G(i,j)+(1-z)*p-G(1,1)
        assert 0 < 100*grad.hi*UNITS < slope*A*S
        if intercept is not None:
            assert 100*offset.hi*UNITS < intercept*A*S
    assert F(1, 2).hi*UNITS < 2*A*S
    assert (3*G(1,3)-2*G(1,2)).hi*UNITS < 2*26240*S
    assert 1000*26240 < 705*A
    for q in range(5):
        for z in range(q+1):
            m = q-z
            whole = F(2, q).hi*UNITS
            extra = (3*G(2,3)-2*G(1,1))/2 if m == 1 else F(2, m)
            cost = min(whole, z*A*S + extra.hi*UNITS)
            assert cost <= (q*A+(4-z)*C)*S
            assert 1000*cost <= (4000+705*(q-4)+109*(4-z))*A*S
    print('All angular bounds verified.')


def counts():
    # Normalized sum of charges in units 10^(-7), without the factor S.
    for n in range(24, 31):
        upper = 2*n-5+[0, 0, 1, 1, 2, 3, 4][n-24]
        row = []
        for t in range((n+2)//3, n-15):
            w = 3*t-n
            rhs = 2*A*EDGES[w]+2*C*(2*w-EDGES[w])
            need = 3*t+(UNITS-rhs+2*A-1)//(2*A)
            row.append(need)
            if (n,t) not in ((29,13),(30,13),(30,14)):
                assert upper < need
        print(n, 'rays, edge upper bound', upper, 'required from smallest T up:', row)
    # The last two numerical exclusions on 30 rays with 13 bases.
    assert 6393*A < 100*UNITS
    assert (10*(36+22)+18)*A + 120*C < 10*UNITS
    assert 6427*A < 100*UNITS


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    small_graphs()
    angular()
    counts()
