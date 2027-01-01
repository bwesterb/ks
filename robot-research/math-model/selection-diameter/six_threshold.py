"""Replay the sharp six-basis threshold of 088k. Needs Python 3.10+ and C++20."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import lzma
import os
import subprocess
import tempfile

import six_cap as six
import five_cap as cap
import five_patterns as fp
import six_turns as turns

assert __debug__
HERE = Path(__file__).resolve().parent
BOUND = F(7247, 100000)


def forces(lines):
    # The moved pole brings the exclusions strictly below 53/500.
    a = F(890558, 10**6)
    b = F(1414214, 10**6)
    assert a*a < (1-BOUND)*(1-2*BOUND) and b*b > 2
    assert (1-a+b*BOUND)/2 < F(53, 500)
    counts = Counter()
    for j, (H, E) in enumerate(fp.patterns()):
        p, Y = cap.eliminate(H)
        p, Y = p+(0,), [y+(0,) for y in Y]
        z = (0,)*(len(p)-1)+(1,)
        pairs = [t for t in H if len(t) == 2]
        zeros = [(y, cap.minus(y, p)) for y in Y+[z]]
        zeros += [(Y[i], Y[k]) for i, k in fp.edges(H)+list(E)]
        for mask in product((0, 1), repeat=len(pairs)):
            if not any(mask):
                continue
            if len({i for t, m in zip(pairs, mask) if m for i in t}) < 2*sum(mask):
                continue
            tag, index, label, *row = next(lines).split()
            assert (tag, index, label) == ('F', str(j), ''.join(map(str, mask)))
            w, *rest = map(int, row)
            # Duplicate weight on a zero vector to allow twice the threshold on p-z.
            low = [cap.minus(p, z), (0,)*len(p)]
            more = []
            for (i, k), m in zip(pairs, mask):
                v = cap.minus(p, Y[i], Y[k])
                if m:
                    more.append((v, z))
                else:
                    low.append(v)
            weights = [w, w]+[2*x for x in rest]
            cap.check_form(weights, p, low, zeros+more, [], BOUND)
            counts[j] += 1
    assert len(counts) == 24 and sum(counts.values()) == 493
    print('one force', sum(counts.values()), flush=True)


def bands(j, H, E, lines):
    assert H == turns.PAIRS
    assert set(H+E) == set(turns.flows(j, 2, 2))
    p, Y = cap.eliminate(H)
    low = [cap.minus(p, Y[i], Y[k]) for i, k in H]
    zeros = [(y, cap.minus(y, p)) for y in Y]+[(Y[i], Y[k]) for i, k in H+E]
    counts = Counter()

    def check(key, build, scalar=False):
        row = next(lines).split()
        assert tuple(row[:len(key)+1]) == (str(j), *map(str, key))
        data = list(map(int, row[len(key)+1:]))
        m = data.pop(0) if scalar else 0
        cap.check_form(data, p, low, zeros, [build(m)], BOUND)
        counts[key[0]] += 1
        return turns.interval(m)/100

    lo, hi, sums, contacts = [], [], [], {}
    for i, x in enumerate(Y):
        lo.append(check(('l', i), lambda m: [(m, p, p), (-100, x, x)], True))
        hi.append(check(('u', i), lambda m: [(-m, p, p), (100, x, x)], True))
    for k, (i, r) in enumerate(H):
        sums.append(check(('p', k), lambda m: [(-m, p, p), (100, Y[i], Y[i]),
                                                 (100, Y[r], Y[r])], True))
    for k, (i, r) in enumerate(E):
        contacts[i, r] = check(('e', k), lambda m: [(m, p, p), (-100, Y[i], Y[i]),
                                                     (-100, Y[r], Y[r])], True)
    # Opposite sides at the first interior vertex, and at both for 48.
    for x, y, z in ([(0, 1, 2), (1, 0, 8)] if j == 48 else [(2, 0, 5)]):
        assert all(tuple(sorted([x, i])) in H+E for i in [y, z])
        for t, (a, b) in enumerate([(y, z), (z, y)]):
            check(('w', x, y, z, t),
                  lambda m: [(1, Y[a], cap.minus(Y[b], Y[a]))])
    if j == 63:
        check(('o',), lambda m: [(1, Y[2], Y[2]), (-1, Y[6], Y[6])])

    # The three direct turns are each less than pi/3.
    for i, k in turns.path_edges(turns.paths(j)[0]):
        s = contacts.get((i, k), turns.interval(1)-turns.interval(7247)/100000)
        assert all((4*lo[v]-1).l > 0 for v in (i, k))
        assert (10*s-7).l > 0
        assert 3*F(1, 4)*(F(7, 10)-F(1, 4)) > F(3, 10)
    box = turns.isolate(j)
    turns.outside(j, box, (lo, hi, sums, contacts))
    if j == 48:
        turns.example(box)
    print('bounds', j, sum(counts.values()), flush=True)


def run(binary, lines):
    for pairs, n, expected in [(6, 37, 68), (5, 120, 338), (4, 253, 463)]:
        groups = list(six.systems(pairs))
        assert len(groups) == n
        count = Counter()
        for j, (H, extra) in enumerate(six.generate(binary, groups)):
            assert next(lines).strip() == f'P {pairs} {j}'
            if pairs == 6 and j in [48, 63]:
                bands(j, H, extra, lines)
            else:
                six.examine(H, extra, lines, count, BOUND)
        assert j+1 == expected
        print(pairs, n, j+1, dict(count), flush=True)
    forces(lines)
    assert next(lines, None) is None


if __name__ == '__main__':
    six.angular(BOUND)
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / 'six_patterns'
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++20',
                        HERE / 'six_patterns.cpp', '-o', binary], check=True)
        with lzma.open(HERE / 'six_threshold.txt.xz', 'rt') as lines:
            run(binary, lines)
