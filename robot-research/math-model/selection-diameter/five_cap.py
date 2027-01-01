"""Integer checks for the five-basis cap threshold of 088h.

Use Python 3 with assertions enabled. No optimiser is needed.
"""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'zero-arcs'))
import five_patterns as patterns
import propagation

assert __debug__
BOUND = Fraction(53, 500)
assert 5*(1-BOUND)**2 < 4  # 1 - 2/sqrt(5) < BOUND


def unit_vectors(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def plus(*rows):
    return tuple(map(sum, zip(*rows, strict=True)))


def minus(a, *rows):
    return tuple(x-y for x, y in zip(a, plus(*rows), strict=True))


def check(key, pole, low, zeros, nonnegative=()):
    inequalities = [[(1, u, v)] for u, v in nonnegative]
    check_form(certificates.pop(key), pole, low, zeros, inequalities, BOUND)


def check_form(raw, pole, low, zeros, inequalities, bound):
    """Check twice a weighted form. Inequalities are sums of inner products."""
    weights = iter(raw)
    n = len(pole)
    matrix = [[0]*n for _ in range(n)]

    def dot(u, v, k):
        for i, a in enumerate(u):
            if a:
                for j, b in enumerate(v):
                    if b:
                        matrix[i][j] += k*a*b
                        matrix[j][i] += k*a*b

    total = 0
    for v in low:
        w = next(weights)
        assert w >= 0
        total += w
        dot(v, v, bound.denominator*w)
    assert total > 0
    dot(pole, pole, -bound.numerator*total)
    for terms in inequalities:
        w = next(weights)
        assert w >= 0
        for coeff, u, v in terms:
            dot(u, v, -bound.denominator*w*coeff)
    for u, v in zeros:
        dot(u, v, bound.denominator*next(weights))
    assert next(weights, None) is None
    propagation.positive_definite(matrix)


def forced(rows):
    assert [len(row) for row in rows] == [2,2,2,2,3]
    vectors = unit_vectors(11)
    pole = plus(*vectors[-3:])
    zeros = [(v, minus(v, pole)) for v in vectors]
    low = []
    for i, row in enumerate(rows):
        for j, cause in enumerate(row):
            v = vectors[2*i+j]
            if cause:
                assert 1 <= cause <= i
                a = 2*cause-2
                zeros.append((v, minus(v, vectors[a], vectors[a+1])))
            else:
                low.append(v)
            if i < 4 and j:
                zeros.append((v, vectors[2*i]))
    key = 'C' + '-'.join(''.join(map(str, row)) for row in rows)
    check(key, pole, low, zeros)


def eliminate(groups):
    """Eliminate one projection from each full orthogonal triple."""
    v = unit_vectors(1 + patterns.vertices(groups))
    for group in groups:
        if len(group) == 3:
            d = minus(v[0], *(v[i+1] for i in group))
            k = next(i for i, a in enumerate(d) if i and a)
            assert abs(d[k]) == 1
            v = [tuple(a - row[k]*b*d[k]
                       for i, (a, b) in enumerate(zip(row, d)) if i != k)
                 for row in v]
    for group in groups:
        if len(group) == 3:
            assert plus(*(v[i+1] for i in group)) == v[0]
    return v[0], v[1:]


def light_pair(groups, graph):
    """Apply 088b (3) at both ends of a pair."""
    pairs = [g for g in groups if len(g) == 2]

    def light(x):
        choices = [b for pair in pairs if x not in pair
                   for a, b in (pair, pair[::-1]) if a in graph[x]]
        return any(v in graph[u] for u, v in combinations(choices, 2))

    return any(light(x) and light(y) for x, y in pairs)


def residual(j, groups, extra):
    edges = patterns.edges(groups) + list(extra)
    graph = [set() for _ in range(patterns.vertices(groups))]
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    if light_pair(groups, graph):
        return 'two light'
    if j in (11,13,15):
        assert groups == tuple((i,i+1) for i in range(0,10,2))
        expected = {
            11: '02 04 16 18 27 35 39',
            13: '02 04 16 18 27 39 58',
            15: '02 04 16 27 35 48 79',
        }
        assert extra == tuple(tuple(map(int, e)) for e in expected[j].split())
        return '088f and 088g'

    pole, v = eliminate(groups)
    low = [minus(pole, v[a], v[b]) for a, b in (g for g in groups if len(g) == 2)]
    zeros = [(y, minus(y, pole)) for y in v] + [(v[a], v[b]) for a, b in edges]
    if j in (20,21):
        assert {1,2,4} <= graph[0]
        for y, z in combinations([1,2,4], 2):
            for i, k in enumerate([y,z]):
                # P_y dot P_z >= ||P_k||^2. The two orientations
                # use P_k dot (P_other - P_k) >= 0.
                other = z if k == y else y
                term = (v[k], minus(v[other], v[k]))
                check(f'W{j}-{y}{z}{i}', pole, low, zeros, [term])
        return 'six tests'
    check(f'P{j}', pole, low, zeros)
    return 'one test'


if __name__ == '__main__':
    certificates = {}
    for line in (HERE / 'five_cap.txt').read_text().splitlines():
        key, *weights = line.split()
        assert key not in certificates
        certificates[key] = list(map(int, weights))
    print('forms', len(certificates))
    propagation.DELTA[5] = BOUND
    chains = list(propagation.selections(4))
    for rows in chains:
        forced(rows)
    print('forced', len(chains))
    tally = {}
    for j, (groups, extra) in enumerate(patterns.patterns()):
        key = residual(j, groups, extra)
        tally.setdefault(key, []).append(j)
    assert j == 23 and not certificates
    print(tally)
