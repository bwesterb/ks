"""Reproduce the exact checks for 046d or 046e. No external Python packages."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations as choose
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import parameter as g

BASES = [s.split() for s in [
    '01 06 08', '01 12 19', '12 23 27', '23 34 36', '34 45 48', '45 57 59',
    '06 36 a', '27 57 b', '08 48 c', '19 59 d']]
RAYS = list(g.RAYS)


def active(exceptional):
    adj = {x: set() for x in RAYS}
    for x, y in choose(RAYS, 2):
        p = g.dot(g.RAYS[x], g.RAYS[y])
        if {x, y} == {'c', 'd'}:
            assert p == g.mul(g.T, g.EXCEPTION)
            if not exceptional:
                continue
        elif any(x in b and y in b for b in BASES):
            assert not p
        else:
            assert g.condition(p, exceptional) == g.NO
            continue
        adj[x].add(y)
        adj[y].add(x)

    def visit(selected):
        for b in BASES:
            if selected.isdisjoint(b):
                for x in b:
                    if selected.isdisjoint(adj[x]):
                        yield from visit(selected | {x})
                return
        yield selected
    return adj, list(visit(set()))


def partitions(points):
    slots = [[], [], []]

    def visit(i, used):
        if i == len(points):
            yield tuple(map(tuple, slots))
            return
        for j in range(min(used+1, 3)):
            slots[j].append(points[i])
            yield from visit(i+1, max(j+1, used))
            slots[j].pop()
    yield from visit(0, 0)


@lru_cache(None)
def restrictions(slots):
    # All equations on u must hold together.
    p = ()
    fixed, single = [], []
    for group in slots:
        if len(group) < 2:
            if group:
                single.append(g.RAYS[group[0]])
            continue
        y = g.normal(g.RAYS[group[0]], g.RAYS[group[1]])
        fixed.append(y)
        for x in group[2:]:
            p = g.common(p, g.dot(y, g.RAYS[x]))
    for a, b in choose(fixed, 2):
        p = g.common(p, g.dot(a, b))
    if len(fixed) == 2 and len(single) == 1:
        p = g.common(p, g.det(fixed[0], fixed[1], single[0]))
    if len(fixed) == 1 and len(single) == 2:
        y = fixed[0]
        a, b = single
        f = g.add(g.mul(g.dot(y, y), g.dot(a, b)), g.mul(-1, g.dot(y, a), g.dot(y, b)))
        p = g.common(p, f)
    if len(single) == 3:
        t = g.transversal(*single)
        if t and g.extremes(t)[1] <= 0:
            return g.NO
    return p


def rows(adj, exceptional):
    for k in range(8):
        for points in choose(RAYS, k):
            if any(sum(x in b for x in points) > 1 for b in BASES):
                continue
            for slots in partitions(points):
                if any(adj[x] & adj[y] for group in slots for x, y in choose(group, 2)):
                    continue
                if any(adj[x].intersection(b) for a, b in choose(slots, 2) for x in a):
                    continue
                p = g.condition(restrictions(slots), exceptional)
                if p != g.NO:
                    yield slots, p


def mask(s):
    return sum(1 << RAYS.index(x) for x in s)


def data(adj, options, table, exceptional):
    keys = sorted({p for slots, p in table})
    yield [len(RAYS), len(options), len(table), len(keys)]
    yield list(map(mask, options))
    yield [mask(adj[x]) for x in RAYS]
    for slots, p in table:
        yield [*map(mask, slots), keys.index(p)]
    for p in keys:
        yield [int(g.condition(g.common(p, q), exceptional) != g.NO) for q in keys]


def finish(table, indices, contacts, exceptional):
    n = len(RAYS)
    vectors = list(g.RAYS.values()) + [None]*12
    equations = ()
    links = []
    for i, index in enumerate(indices):
        slots, p = table[index]
        equations = g.common(equations, p)
        start = n + 3*i
        for j, slot in enumerate(slots):
            links.extend((RAYS.index(x), start+j) for x in slot)
        links.extend(choose(range(start, start+3), 2))
    links.extend((n+a, n+b) for a, b in zip(contacts[::2], contacts[1::2]))
    initial = g.condition(equations, exceptional)

    # In a valid realization two different neighbours are independent,
    # hence determine a nonzero normal. Every equation involving only
    # determined positions must vanish for the same u.
    while True:
        for i, j in links:
            if vectors[i] is not None and vectors[j] is not None:
                equations = g.common(equations, g.dot(vectors[i], vectors[j]))
                if g.condition(equations, exceptional) == g.NO:
                    return initial
        for i in range(n, n+12):
            if vectors[i] is not None:
                continue
            neighbours = [vectors[j] for k, j in links if k == i]
            neighbours += [vectors[k] for k, j in links if j == i]
            known = [v for v in neighbours if v is not None]
            if len(known) >= 2:
                vectors[i] = g.normal(*known[:2])
                if not any(vectors[i]):
                    return initial
                break
        else:
            raise AssertionError(('unresolved', indices, contacts))


def verify(program, exceptional):
    adj, options = active(exceptional)
    table = list(rows(adj, exceptional))
    print('exceptional', exceptional, 'active choices', len(options),
          'contact rows', len(table), flush=True)
    text = ''.join(' '.join(map(str, row))+'\n'
                   for row in data(adj, options, table, exceptional))
    output = run([program], input=text, capture_output=True, text=True, check=True)
    totals = Counter()
    for line in output.stdout.splitlines():
        fields = list(map(int, line.split()))
        assert 4 <= len(fields) <= 16 and len(fields) % 2 == 0
        totals[finish(table, fields[:4], fields[4:], exceptional)] += 1
    print(output.stderr.strip())
    print('all discarded by normal completion', dict(totals))
    if len(RAYS) == 18:
        assert totals == {g.EXCEPTION: 1062}
        return
    assert totals == ({g.EXCEPTION: 214} if exceptional else {(-2, 0, 1): 68})


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true',
                        help='test the 15-base row of 046e instead of 046d')
    extended = parser.parse_args().extended
    if extended:
        g.RAYS['e'] = g.normal(g.RAYS['c'], g.RAYS['d'])
        BASES.append(['c', 'd', 'e'])
        RAYS.append('e')
    with TemporaryDirectory() as work:
        source = Path(__file__).with_name('cover.cpp')
        binary = Path(work)/'cover'
        run(['g++', '-std=c++17', '-O3', source, '-o', binary], check=True)
        for case in ((True,) if extended else (False, True)):
            verify(binary, case)
