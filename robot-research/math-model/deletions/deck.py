"""Deletion colourings of real KS systems. Exact checks for 068."""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'base-types'))
from profiles import bits, graph, rows
import cubic


def normal(u):
    k = gcd(*u)
    if next(a for a in u if a) < 0:
        k = -k
    return tuple(a//k for a in u)


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def reflect(u):
    q = (5, -12, 16)
    return normal(tuple(dot(q,q)*a-2*dot(q,u)*b for a, b in zip(u, q)))


def integer(rays):
    assert len({normal(u) for u in rays}) == len(rays)
    g = {1 << i: sum(1 << j for j,v in enumerate(rays) if not dot(u,v))
         for i,u in enumerate(rays)}
    bases = [a|b|c for a,b,c in combinations(g, 3) if g[a]&b and g[b]&c and g[c]&a]
    return g, bases


def example():
    source = HERE.parents[1]/'experiments/forced-rays/always-1-on-29.txt'
    R = [tuple(map(int, row.split())) for row in source.read_text().splitlines()
         if row and row[0] != '#']
    g, bases = integer(R)
    assert (len(R), len(bases), sum(v.bit_count() for v in g.values())) == (29,17,130)
    x = 1 << R.index((1,0,0))
    z = 1 << R.index((1,-1,0))
    side = list(rows(g, bases, extra=sum(g)))
    assert len(side) == 2 and all(s & x and s & z for s in side)
    for u in g:
        assert any(rows(g, [b for b in bases if not b & u], banned=u | z))
    a,b,v = (3,3,-4), (25,-9,12), (0,4,3)
    assert reflect(a) == b and reflect(b) == a and reflect(v) == v
    g, bases = integer([a,b,v] + R + list(map(reflect,R)))
    assert len(bases) == 35 and sum(m.bit_count() for m in g.values()) == 274
    assert g[1] == (6 | (z << 3)) and g[2] == (5 | (z << 32))
    assert g[4] == (3 | (x << 3) | (x << 32))
    return g, bases


def inspect(g, bases):
    assert not any(rows(g, bases))
    deck = {}
    owners = defaultdict(set)
    swaps = Counter()
    for v in g:
        left = [b for b in bases if not v & b]
        deck[v] = set(rows(g, left, extra=sum(g)^v, banned=v))
        assert deck[v]
        for s in deck[v]:
            owners[s].add(v)
            blockers = s & g[v]
            assert blockers
            if blockers.bit_count() == 1:
                swaps[v,blockers] += 1
    assert all(swaps[y,x] == n for (x,y),n in swaps.items())
    missed = Counter()
    for s, deletions in owners.items():
        gaps = [b for b in bases if not b & s]
        assert gaps
        assert deletions == (set(bits(gaps[0])) if len(gaps) == 1
                             else set(bits(gaps[0] & gaps[1])))
        missed[len(gaps)] += 1
    support = {x: sum(v for v in deck if any(s & x for s in deck[v])) for x in g}
    assert all(support[x]&y for x,y in swaps)
    print(len(g), 'misses', sorted(missed.items()))
    print('support histogram', sorted(Counter(a.bit_count() for a in support.values()).items()))
    print('swap pairs', len(swaps)//2, 'swap witnesses', sum(swaps.values())//2)
    if len(g) == 61:
        assert [x for x in g if not support[x]] == [4]
        assert all(g[4] & s and (g[4] & s).bit_count() == 2 for s in deck[4])
    return (sum(map(len, deck.values())), len(owners), missed[1],
            min(m.bit_count() for m in support.values()),
            min((m & g[x]).bit_count() for x,m in support.items()))


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    assert inspect(*graph('ck31')[:2]) == (350,218,66,23,2)
    assert inspect(*graph('peres33')[:2]) == (936,536,200,28,2)
    assert inspect(*cubic.system()[:2]) == (5910,3718,1096,30,2)
    assert inspect(*example()) == (888,544,172,0,0)


if __name__ == '__main__':
    main()
