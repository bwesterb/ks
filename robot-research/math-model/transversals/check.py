"""Integer certificates for 021. Run with python3 check.py, or pass --lines."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys


def profiles(n, t):
    """Overcount the possible base graphs using only degrees and handshake."""
    s = 3*t - n
    for b, c in product(range(t+1), repeat=2):
        a = 2*s - 2*b - 3*c
        loose = t - a - b - c
        if min(a, loose) < 0:
            continue
        for u, v, w in product(range(s+1), repeat=3):
            i, j, k = a-u-v, 2*b-u-w, 3*c-v-w
            if min(i, j, k) < 0 or any(x % 2 for x in (i, j, k)):
                continue
            yield (3*loose, 2*a, b, i//2, u, v+j//2, w, k//2)


def signature(line):
    bases = [tuple(map(int, b.split(','))) for b in line.split()]
    r = Counter(x for b in bases for x in b)
    z = Counter()
    for b in bases:
        for x in b:
            z[x] += sum(r[y]-1 for y in b if y != x)
    counts = Counter((r[x], z[x]) for x in r)
    return tuple(counts[a, j] for a in (1, 2) for j in range(2*a+1))


def coefficients(n, t, price, costs=None):
    h, alpha, beta, pp, ps, ss = price
    assert h > 0 and min(alpha, beta) >= 0
    # S to P is the negative reverse of P to S.
    table = {(1, 1): pp, (1, 2): ps, (2, 1): [-x for x in ps[::-1]], (2, 2): ss}
    for (a, b), row in table.items():
        assert len(row) == t-5
        for k in range(1, t-4):
            for l in range(1, t-3-k):
                assert row[k-1] + table[b, a][l-1] <= 0
    s = 3*t-n
    p = n-s
    constant = alpha*s*(s-1) + beta*p*(p-1)
    weights = []
    for a in (1, 2):
        for z in range(2*a+1):
            values = {}
            for m in range(t-4):
                for q in range(m+1):
                    k = z+m+q
                    if k > t-5:
                        continue
                    u = z+q
                    v = 2*a + m-u
                    charge = 0 if not m else (
                        (m-q)*table[a, 1][k-1] + q*table[a, 2][k-1])
                    values[m, q] = (h*m - charge
                                    - alpha*(u*(u-1) + (a == 2)*q)
                                    - beta*(v*(v-1) + (a == 1)*(m-q)))
            weights.append(max(values.values()))
            if costs is not None:
                for (m, q), value in values.items():
                    costs[a, z, m, q] = weights[-1] - value
    return constant, weights, 2*h


def bound(coefs, sig):
    c, weights, divisor = coefs
    return (c + sum(x*y for x, y in zip(sig, weights))) // divisor


def verify():
    from prices import PRICES
    assert __debug__, "Run with assertions enabled"
    expected = {(29, 11): 40, (29, 12): 39, (29, 13): 38, (29, 14): 36,
                (30, 11): 44, (30, 12): 43, (30, 13): 42, (30, 14): 40}
    assert PRICES.keys() == expected.keys()
    histograms = {11: {38: 1, 39: 4, 40: 2},
                  12: {37: 2, 38: 19, 39: 32},
                  13: {36: 15, 37: 285, 38: 126}}
    costs = {}
    coefficients(29, 13, PRICES[29, 13][0], costs)
    assert [min(x for (a, z, m, q), x in costs.items() if a == 1 and m == j)
            for j in (0, 1)] == [420, 170]
    assert [costs[2, z, 0, 0] for z in range(5)] == [382, 278, 194, 130, 86]
    costs = {}
    coefficients(29, 11, PRICES[29, 11][1], costs)
    assert min(x for (a, z, m, q), x in costs.items() if a == 2 and z == q == 0) == 8
    for (n, t), prices in PRICES.items():
        coefs = [coefficients(n, t, row) for row in prices]
        sigs = set(profiles(n, t))
        limit = max(bound(coefs[0], sig) for sig in sigs)
        assert limit == expected[n, t]
        print(n, t, 'universal', limit)
        if n == 29 and t in (11, 12, 13):
            source = Path(__file__).resolve().parents[1] / 'flat-data' / f'flat{t}.txt'
            counts = Counter()
            for i, line in enumerate(source.read_text().splitlines(), 1):
                sig = signature(line)
                assert sig in sigs
                limit = min(bound(c, sig) for c in coefs)
                if '--lines' in sys.argv:
                    print('line', i, 'E <=', limit)
                counts[limit] += 1
            assert counts == histograms[t]
            print('by line', sorted(counts.items()))


if __name__ == '__main__':
    verify()
