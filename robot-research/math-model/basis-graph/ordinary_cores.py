"""108d. Enumerate the graph on the ten ordinary rays, marking its basis pairs."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import sys

import geometry as geo

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/'loose-thirteen'), str(ROOT/'local-freedom')]
import tally
from through_eleven import P_MINUS

TEN = range(10)
EDGES = tuple(combinations(TEN, 2))


def shapes():
    source = ROOT/'flat-data/flat13.txt'
    for i, line in enumerate(source.read_text().splitlines(), 1):
        if tally.group(line) not in ('remaining 000', 'remaining 001'):
            continue
        bases = [tuple(map(int, t.split(','))) for t in line.split()]
        shared = sorted(x for x, n in Counter(x for b in bases for x in b).items() if n == 2)
        assert len(bases) == 13 and len(shared) == 10
        rows = [tuple(j for j, x in enumerate(shared) if x in b) for b in bases]
        yield i, int(any(len(b) == 3 for b in rows)), geo.graph(10, rows), shared, bases


def independent(g, m):
    return not any(g[i] & m for i in TEN if m >> i & 1)


def choices(g):
    """Add ordinary contacts in increasing order and meet every six-clause."""
    z = [v.bit_count() for v in g]
    a = list(g)
    k = [max(2, d) for d in z]
    six = [m for m in range(1024) if m.bit_count() == 6 and independent(g, m)]
    possible = []
    for i, j in EDGES:
        if z[i]+z[j] > 3 or max(z[i], z[j]) > 2 or g[i] >> j & 1:
            continue
        mask = (1 << i) | (1 << j)
        hits = sum(1 << x for x, m in enumerate(six) if m & mask == mask)
        possible.append((i, j, hits))

    def cost(i):
        d = (a[i] ^ g[i]).bit_count() + 1
        return z[i] + 2*d + int(z[i] == 0 and d == 1)

    def visit(start, pending, selected):
        if not pending:
            yield tuple(a), selected
        for p in range(start, len(possible)):
            i, j, hits = possible[p]
            if a[i] & a[j] or any(a[u] & a[j] for u in TEN if a[i] >> u & 1):
                continue
            vi, vj = cost(i), cost(j)
            if max(vi, vj) > 5 or vi+vj > 9:
                continue
            if any(k[u]+v > 9 for x, v in ((i, vi), (j, vj))
                   for u in TEN if (a[x] ^ g[x]) >> u & 1):
                continue
            old = k[i], k[j]
            k[i], k[j] = vi, vj
            a[i] |= 1 << j
            a[j] |= 1 << i
            yield from visit(p+1, pending & ~hits, selected+((i, j),))
            k[i], k[j] = old
            a[i] ^= 1 << j
            a[j] ^= 1 << i

    yield from visit(0, (1 << len(six))-1, ())


def automorphisms(g):
    order = sorted(TEN, key=lambda x: -g[x].bit_count())
    targets = [[y for y in TEN if g[x].bit_count() == g[y].bit_count()] for x in order]
    image = [None]*10

    def visit(d, left):
        if d == 10:
            yield tuple(image)
            return
        i = order[d]
        for j in targets[d]:
            if not (left >> j & 1):
                continue
            if any((g[i] >> x & 1) != (g[j] >> image[x] & 1) for x in order[:d]):
                continue
            image[i] = j
            yield from visit(d+1, left ^ (1 << j))

    yield from visit(0, 1023)


def representatives(g):
    """Keep the first subset in each orbit of the marked graph."""
    tabs = [{(i, j): 1 << (10*min(v[i], v[j])+max(v[i], v[j])) for i, j in EDGES}
            for v in automorphisms(g)]
    seen = set()
    count = 0
    for a, contacts in choices(g):
        count += 1
        code = sum(1 << (10*i+j) for i, j in contacts)
        if code in seen:
            continue
        orbit = {sum(tab[e] for e in contacts) for tab in tabs}
        assert code in orbit and seen.isdisjoint(orbit)
        seen.update(orbit)
        yield a, contacts, len(orbit)
    assert count == len(seen)


def special():
    line, = [l for l in (ROOT/'basis-graph/starts15.txt').read_text().splitlines()
             if l.startswith('8 ')]
    tags, coords = line[2:].split('|')
    g = geo.letters(tags)
    p = [tuple(map(int, v.split(','))) for v in coords.split()]
    assert geo.faithful(g, p) and geo.independent(g, p)
    return g, p


def check():
    initial, coordinates = special()
    totals = Counter()
    plain = defaultdict(set)
    bad = Counter()
    dist = Counter()
    for i, f, g, shared, bases in shapes():
        totals[f, 'shapes'] += 1
        for a, contacts, weight in representatives(g):
            assert geo.three(a)
            label = geo.canon(a)
            plain[f].add(label)
            totals[f, 'all'] += weight
            totals[f, 'marked'] += 1
            dist[f, len(contacts)] += 1
            if label == P_MINUS:
                assert not f
                bad[i] += 1
                totals[f, 'excluded'] += weight
                continue
            g29 = geo.graph(29, bases+[(shared[x], shared[y]) for x, y in contacts])
            core, ids, order = geo.peel(g29)
            start = []
            if core:
                assert i == 405
                totals[f, 'special'] += 1
                start = [coordinates[x] for x in geo.match(core, initial)]
            p = geo.place(g29, ids, order, start)
            assert geo.faithful(g29, p)
            totals[f, 'placed'] += 1
    print('Petersen minus one edge', bad)
    assert bad == {150: 2, 311: 3, 312: 3, 314: 1}
    for f in (0, 1):
        row = tuple(totals[f, s] for s in ('shapes','all','marked','placed','special'))
        print(f, row, len(plain[f]), 'excluded labelled', totals[f, 'excluded'])
        print([dist[f, t] for t in range(8)])
        assert row == [(29, 84617, 9091, 9082, 0), (49, 25438, 3885, 3885, 1)][f]
        assert len(plain[f]) == [203, 470][f]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    check()
