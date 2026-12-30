"""Small integer certificates for 031. Run with assertions enabled."""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path

C, W, L = range(3)
classes = range(3)

# h, alpha, beta, gamma, delta, then f_CC, f_CW, ..., f_LL at k = 1,...,5.
first = (8, 0, 0, 2, 0, (
    (0, 0, 0, 0, 0), (0, 0, 4, 16, 0), (0, 0, 4, 8, 16),
    (-16, -16, -16, -8, 0), (-2, -2, 0, 0, 2), (-16, -16, -2, 0, 4),
    (-16, -16, -8, -4, 0), (-16, -4, 0, 2, 16), (-3, -3, -1, 1, 3)))
general = (210, 32, 12, 0, 102, (
    (-9, -9, -9, 9, 9), (38, 138, 190, 358, 0), (14, 114, 150, 168, 510),
    (-358, -358, -358, -190, -138), (-100, -100, -42, 42, 100),
    (-306, -306, -54, 30, 150), (-510, -510, -270, -150, -114),
    (-510, -150, -30, 54, 306), (-78, -78, -30, 30, 78)))
separate = (42, 2, 1, 0, 0, (
    (0, 0, 0, 0, 0), (8, 25, 32, 67, 0), (6, 23, 30, 35, 102),
    (-67, -67, -67, -32, -25), (-31, -31, -7, 7, 31), (-64, -64, -6, 6, 30),
    (-102, -102, -54, -30, -23), (-102, -30, -6, 6, 64),
    (-24, -24, -6, 6, 24)))


def prices(row):
    h, alpha, beta, gamma, delta, f = row
    assert h > 0 and min(alpha, beta, gamma, delta) >= 0
    assert gamma % 2 == delta % 2 == 0
    for a, b in product(classes, repeat=2):
        for k, t in product(range(1, 6), repeat=2):
            if k + t <= 7:
                assert f[3*a+b][k-1] + f[3*b+a][t-1] <= 0

    def scores(a, z):
        for q, r, s in product(range(6), repeat=3):
            m = q+r+s
            k = z+m+q
            if k > 5-(a == C):
                continue
            if row == first and r+2*q+z+(2-a) > 5:
                continue
            if row == separate and ((a == C and q) or (a == W and q > 1)):
                continue
            value = h*m - alpha*((q+z)*(q+z-1) + q*(a == C))
            value -= beta*s*(2-a) + (gamma//2)*s*(a == L) + (delta//2)*q*(a == C)
            if m:
                value -= sum(t*f[3*a+b][k-1] for b, t in enumerate((q, r, s)))
            yield value

    types = [(C, z) for z in range(4)] + [(W, 1), (W, 2), (L, 0)]
    return {t: max(scores(*t)) for t in types}


def pattern(line):
    bases = [set(map(int, x.split(','))) for x in line.split()]
    d = Counter(x for base in bases for x in base)
    centres = {x for x in d if d[x] == 2}
    assert len(bases) == 11 and len(d) == 29 and len(centres) == 4
    loose = sum(not (base & centres) for base in bases)
    components = [{x} for x in centres]
    for base in bases:
        touched = [p for p in components if p & base]
        if touched:
            components = [p for p in components if not p & base] + [set.union(*touched)]
    counts = Counter()
    for x in d:
        mates = set.union(*(base for base in bases if x in base)) - {x}
        z = len(mates & centres)
        a = C if x in centres else W if z else L
        counts[a, z] += 1
    return counts, loose, len(components)-1


def main():
    data = Path(__file__).resolve().parents[1] / 'flat-data' / 'flat11.txt'
    patterns = [pattern(line) for line in data.read_text().splitlines()]
    assert len(patterns) == 7
    for row, lines in [(first, [1]), (general, range(2, 8)), (separate, [4, 5])]:
        h, alpha, beta, gamma, delta, _ = row
        weights = prices(row)
        print('h', h, 'weights', *weights.values())
        for i in lines:
            counts, ell, cc = patterns[i-1]
            if row == first:
                assert ell == 6
            upper = sum(n*weights[t] for t, n in counts.items())
            upper += 12*alpha + ell*(11-ell)*beta + comb(ell, 2)*gamma + cc*delta
            print('line', i, 'upper', upper, '/', 2*h, 'floor', upper//(2*h))
            assert upper//(2*h) == (38 if i >= 6 or row == separate else 39)


if __name__ == '__main__':
    assert __debug__
    main()
