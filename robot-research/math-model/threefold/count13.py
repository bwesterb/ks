"""098a. Read 13-vertex C4-free graph6 from geng or saved incidence lists."""
from collections import Counter
import sys


def parse(line):
    tokens = line.strip().split()
    if tokens[0] == 'S':
        tokens = tokens[3:]
    return [tuple(map(int, w.split(','))) for w in tokens]


def build(line):
    """For multiplicity at most three, a triangle is one shared ray."""
    line = line.strip()
    assert len(line) == 14 and line[0] == 76  # graph6 order 13
    bits = 0
    for b in line[1:]:
        bits = bits * 64 + b - 63
    if bits.bit_count() < 9 or bits.bit_count() > 15:
        return
    g = [0] * 13
    for j in range(12, 0, -1):
        for i in range(j-1, -1, -1):
            if bits & 1:
                g[i] |= 1 << j
                g[j] |= 1 << i
            bits >>= 1
    homes = []
    debt = 10
    for i, mask in enumerate(g):
        mask &= ~((2 << i) - 1)
        while mask:
            j = (mask & -mask).bit_length() - 1
            mask &= mask - 1
            c = g[i] & g[j]
            if not c:
                homes.append((i, j))
                debt -= 1
            else:
                assert c & (c-1) == 0
                k = c.bit_length()-1
                if k > j:
                    homes.append((i, j, k))
                    debt -= 2
        if debt < -1:
            return
    # debt = 10 - sum(r-1), so N = 29 + debt.
    if debt not in (0, 1):
        return
    rows = [[] for _ in g]
    for v, home in enumerate(homes):
        for i in home:
            rows[i].append(v)
    n = len(homes)
    for row in rows:
        if len(row) > 3:
            return
        while len(row) < 3:
            row.append(n)
            n += 1
    assert n == 29 + debt
    return rows


def classify(b):
    n = len({v for row in b for v in row})
    assert n in (29, 30) and len(b) == 13
    r = [0] * n
    g = [set() for _ in r]
    for row in b:
        for i in row:
            r[i] += 1
            g[i].update(set(row)-{i})
    h = r.count(3)
    if max(r) > 3:
        return n, -1, 'multiplicity'
    if any(r[i]+r[j] > 5 for i in range(n) for j in g[i]):
        return n, h, 'pair'
    if any(sum(r[i] for i in w) > 7 for w in b):
        return n, h, 'frame'
    z = [sum(r[j] > 1 for j in g[i]) for i in range(n)]
    if any(r[i] == 3 and z[i] < 30-n for i in range(n)):
        return n, h, 'mates'
    e = [int(z[i] <= 1 or r[i] == 1) + (z[i] == 0 and r[i] == 3)
         for i in range(n)]
    if any(sum(2*r[i]+e[i] for i in w) > n-12 for w in b):
        return n, h, 'degree'
    k = [sum(r[j]-1 for j in g[i])+e[i] for i in range(n)]
    if any(r[i]+k[i] > 7 for i in range(n)):
        return n, h, 'plane'
    if h > 3:
        return n, h, 'weight'
    if (h == 3 and n == 29 and
            any(r[i] == 2 and all(r[j] < 3 for j in g[i]) for i in range(n))):
        return n, h, 'domination'
    if h == 3:
        return n, h, '098'
    return n, h, 'survive'


def loose(b):
    r = Counter(v for row in b for v in row)
    return sum(all(r[v] == 1 for v in row) for row in b)


def main():
    counts = Counter()
    by_loose = Counter()
    data = (map(parse, sys.stdin) if '--listed' in sys.argv
            else map(build, sys.stdin.buffer))
    for b in data:
        if b is None:
            continue
        n, h, stage = classify(b)
        counts[n, h, stage] += 1
        if stage == 'survive':
            by_loose[n, h, loose(b)] += 1
    for n in (29, 30):
        if not any(k == n for k,h,i in counts):
            continue
        print('order', n, 'columns = number of threefold rays')
        if counts[n, -1, 'multiplicity']:
            print('multiplicity > 3', counts[n, -1, 'multiplicity'])
        for stage in ('pair','frame','mates','degree','plane','weight',
                      'domination','098','survive'):
            print(stage, *(counts[n,h,stage] for h in range(6)))
        for h in range(3):
            print(h, 'by loose', *(by_loose[n,h,l] for l in range(7)))


if __name__ == '__main__':
    main()
