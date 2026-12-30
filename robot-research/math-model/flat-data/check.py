"""Verify the flat structure lists by enumerating the graph of bases.

Python 3 standard library only. Adjacencies of connected components are
tuples of bitmasks, with vertices numbered from 0. No KS solver or nauty.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def canon(g):
    """Isomorphism invariant on connected graphs. Returns a relabelled graph."""
    n = len(g)

    def visit(parts):
        # Ordered partition refinement by the vector of counts to each cell.
        while True:
            out = []
            for part in parts:
                groups = {}
                for v in bits(part):
                    vector = tuple((g[v] & cell).bit_count() for cell in parts)
                    groups[vector] = groups.get(vector, 0) | 1 << v
                out.extend(groups[v] for v in sorted(groups))
            if len(parts) == len(out):
                break
            parts = out
        if len(parts) == n:
            return tuple(sum(1 << j for j,cell in enumerate(parts)
                             if g[u.bit_length()-1] & cell) for u in parts)
        i = next(i for i,p in enumerate(parts) if p.bit_count() > 1)
        return min(visit(parts[:i] + [1 << v, parts[i] ^ (1 << v)] + parts[i+1:])
                   for v in bits(parts[i]))

    return visit([(1 << n) - 1])


@lru_cache(None)
def connected(e):
    if e == 0:
        return frozenset({(0,)})
    out = set()
    for prev in connected(e-1):
        g = prev + (0,)
        n = len(prev)
        for i in range(n):
            if g[i].bit_count() == 3:
                continue
            # A new edge is allowed iff it does not close a cycle of length ≤4.
            block = 1 << i
            for _ in range(3):
                for v in bits(block):
                    block |= g[v]
            for j in range(i+1, n+1):
                if (block >> j) & 1 or g[j].bit_count() == 3:
                    continue
                a = list(g if j == n else prev)
                a[i] |= 1 << j
                a[j] |= 1 << i
                out.add(canon(tuple(a)))
    return frozenset(out)


def graphs(n, e, least=()):
    if e == 0:
        yield ((0,),)*n
        return
    for m in range(1, e+1):
        for g in connected(m):
            key = (m,g)
            if len(g) <= n and key >= least:
                for rest in graphs(n-len(g), e-m, key):
                    yield (g,)+rest


def read(line, t, n):
    bases = [tuple(map(int, item.split(','))) for item in line.split()]
    assert len(bases)==t and all(len(set(b))==len(b)==3 for b in bases)
    count = Counter(v for b in bases for v in b)
    assert set(count)==set(range(n)) and max(count.values()) <= 2
    adj = [0]*t
    for i,j in combinations(range(t),2):
        k = len(set(bases[i]) & set(bases[j]))
        assert k <= 1
        if k:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    result = []
    remaining = (1 << t)-1
    while remaining:
        block = remaining & -remaining
        last = 0
        while last != block:
            last = block
            for v in bits(block):
                block |= adj[v]
        remaining ^= block
        comp = tuple(sum(1 << j for j,v in enumerate(bits(block)) if adj[u] >> v & 1)
                     for u in bits(block))
        result.append(canon(comp))
    return tuple(sorted(result))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for t in (11,12,13):
        path = Path(__file__).with_name(f'flat{t}.txt')
        records = [read(line,t,29) for line in path.read_text().splitlines()]
        expected = {tuple(sorted(g)) for g in graphs(t,3*t-29)}
        assert len(set(records)) == len(records)
        assert set(records) == expected
        print(t,'bases:',len(records),'structures, by loose count:',
              dict(sorted(Counter(g.count((0,)) for g in records).items())))
