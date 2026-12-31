"""Verify the overlapping ring certificates of 060k. Standard Python 3."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import factorial, prod
from pathlib import Path

from pentagons import sign, read, mul, product, seeds


PRICES = {'A5': 115, 'A7': 114, 'B5': 80, 'H5': 40, 'H7': 40}


def prices():
    # A_m costs m*2/pi*acos(2*cos(pi/m)-1) quarter-turns.
    # pi lies between 3.14159 and 3.14160. Alternate the cosine series.
    lo, hi = Fraction(314159, 100000), Fraction(314160, 100000)

    def series(t, n):
        return sum((-1)**i * t**(2*i) / factorial(2*i) for i in range(n+1))

    for m in (5, 7):
        a = PRICES['A'+str(m)]*hi/(80*m)
        b = lo/m
        assert 0 < a < 1 and 0 < b < 1
        assert series(a, 5) > 2*series(b, 4)-1


def geometry(name):
    if name == 'cubic':
        rays = [v[-i:]+v[:-i] for v in seeds.values() for i in range(3)]
        times = product
    else:
        rays, _ = read(name+'.txt')
        times = mul

    def inner(x, y):
        return tuple(map(sum, zip(*(times(a, b) for a, b in zip(x, y)))))

    def normal(x, y):
        def entry(i):
            j, k = (i+1) % 3, (i+2) % 3
            return tuple(a-b for a, b in zip(times(x[j], y[k]), times(x[k], y[j])))
        return tuple(map(entry, range(3)))

    n = len(rays)
    assert all(any(inner(x, x)) for x in rays)
    assert all(any(inner(z, z)) for x, y in combinations(rays, 2)
               for z in [normal(x, y)])
    dot = [[sign(inner(x, y)) for y in rays] for x in rays]

    @lru_cache(None)
    def side(v, a, b):
        # Sign of sin(2 phi), phi measured from a to b about v.
        return dot[a][b]*sign(inner(rays[v], normal(rays[a], rays[b])))

    return dot, side


def worst_cuts(dot, turns):
    # A and H charge separated pairs, B charges unseparated ones.
    # Split the perpendicular pairs through the pivot in every possible way.
    values = {}
    for v in range(len(dot)):
        mates = [x for x in range(len(dot)) if not dot[v][x]]
        for k in range(1 << (len(mates)-1)):
            bits = {x: (k >> j) & 1 for j, x in enumerate(mates)}
            if any(not dot[x][y] and bits[x] == bits[y]
                   for x, y in combinations(mates, 2)):
                continue
            values[v, k] = sum(w for a, b, same, w in turns[v]
                               if (bits[a] == bits[b]) == same)
    return values


def check(name, target):
    lines = Path(__file__).with_name('arcs-'+name+'.txt').read_text().splitlines()
    title, scale = lines[0].split()
    scale = int(scale)
    assert title == name and scale > 0
    dot, side = geometry(name)
    n = len(dot)

    # Count one elementary open gap just after each distinct marked
    # frame on each pivot circle. Either original companion can name
    # a frame that contains both members of a perpendicular pair.
    marks = []
    for v in range(n):
        mates = [x for x in range(n) if dot[v][x] == 0]
        marks.append([x for x in mates if all(dot[x][y] for y in mates if y < x)])
    load = {(v, x): 0 for v in range(n) for x in marks[v]}

    turns = [[] for _ in range(n)]
    counts = Counter()
    for line in lines[1:]:
        amount, kind, *data = line.split()
        w, ring = int(amount), list(map(int, data))
        m = len(ring)
        label = kind+str(m)
        assert w > 0 and label in PRICES
        assert len(set(ring)) == m and all(0 <= v < n for v in ring)
        assert all(not dot[v][ring[j-1]] for j, v in enumerate(ring))
        assert all(dot[v][ring[j-2]] for j, v in enumerate(ring))
        if kind == 'A':
            assert prod(dot[v][ring[j-2]] for j, v in enumerate(ring)) == 1
        counts[label] += w
        for j in (range(0, m-1, 2) if kind == 'H' else range(m)):
            v, a, b = ring[j], ring[j-1], ring[(j+1) % m]
            turns[v].append((a, b, kind == 'B', w))
            s = side(v, a, b)
            assert s
            for x in marks[v]:
                l, r = side(v, a, x), side(v, x, b)
                if not l:
                    assert r
                    inside = s > 0
                elif not r:
                    inside = s < 0
                else:
                    inside = l == r
                if inside != (kind == 'B'):
                    load[v, x] += w
    assert 0 < max(load.values()) <= scale
    total = sum(PRICES[k]*counts[k] for k in PRICES)
    assert total >= 40*scale*target
    if name == 'peres33':
        assert not counts['A7']
        cuts = worst_cuts(dot, turns)
        assert max(cuts.values()) <= scale
        print(name, 'loads over all local cuts', Counter(cuts.values()))
    print(name, 'rings', len(lines)-1, 'gaps', len(load),
          'scale', scale, 'counts', [counts[k] for k in PRICES],
          'lower bound', Fraction(total, 40*scale), 'load', Counter(load.values()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    prices()
    check('ck31', 30)
    check('peres33', 32)
    check('cubic', 37)
