"""Boundary types of the three deleted axes. Exact examples for note 056."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'interior'))
from completion import example, perpendicular


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def graph(name):
    rays = sorted(example(name))
    n = len(rays)
    g = {1 << x: sum(1 << y for y in range(n) if perpendicular(rays[x], rays[y]))
         for x in range(n)}
    bases = [a | b | c for a, b, c in combinations(g, 3)
             if g[a] & b and g[a] & c and g[b] & c]
    axes = sum(1 << x for x, ray in enumerate(rays) if ray.count(0) == 2)
    assert axes in bases
    return g, bases, axes


def rows(g, bases, extra=0, selected=0, banned=0):
    """Cover listed positive triples, then extend over the specified boundary."""
    remaining = [b & ~banned for b in bases if not b & selected]
    if remaining:
        for x in bits(min(remaining, key=int.bit_count)):
            yield from rows(g, bases, extra, selected | x, banned | g[x] | x)
        return
    yield selected
    available = extra & ~banned
    for x in bits(available):
        available ^= x
        yield from rows(g, (), available, selected | x, banned | g[x] | x)


def boundary(g, bases, frame):
    axes = list(bits(frame))
    assert len(axes) == 3
    outside = [b for b in bases if not b & frame]
    planes = [g[x] & ~frame for x in axes]
    pairs = [[b & ~frame for b in bases if b != frame and b & x] for x in axes]
    assert all(not q & r for q, r in combinations(planes, 2))
    assert all(q.bit_count() == 2 for group in pairs for q in group)

    def state(s, h, group):
        if not s & h:
            return 'O' if group else 'F'
        return 'Z' if all(s & q for q in group) else 'D'

    kind = [(len(group), h.bit_count()-2*len(group)) for group, h in zip(pairs, planes)]
    types = {''.join(state(s, h, group) for h, group in zip(planes, pairs))
             for s in rows(g, outside, sum(planes))}
    return kind, types, len(outside)


def canonical(kind, types):
    return min((tuple(kind[i] for i in p),
                tuple(sorted(''.join(row[i] for i in p) for row in types)))
               for p in permutations(range(3)))


def check(name):
    g, bases, central = graph(name)
    assert not any(rows(g, bases))
    counts = Counter()
    optional = []
    for b in bases:
        kind, types, t = boundary(g, bases, b)
        assert types and all('D' in row or row.count('O') >= 2 or row == 'ZZZ'
                             for row in types)
        essential = any(rows(g, [q for q in bases if b != q]))
        assert ('ZZZ' in types) == essential
        assert essential or all(k for k, _ in kind)
        if not essential:
            optional.append(b)
        counts[t, canonical(kind, types)] += 1
        if b == central:
            print(name, 'central', t, len(types), 'types', *sorted(types))
            assert t == {'ck31': 8, 'peres33': 6}[name]
    print(name, 'rays', len(g), 'bases', len(bases))
    for (t, (kind, types)), count in sorted(counts.items()):
        print(count, 'copies', t, 'residual bases', kind, *types)
    assert len(optional) == {'ck31': 0, 'peres33': 3}[name]
    if optional:
        active = [b for b in bases if b not in optional]
        assert len(active) == 13 and not any(rows(g, active))
        kind, types, t = boundary(g, active, central)
        assert kind == [(2, 2)]*3 and t == 6 and len(types) == 24
        print('Deleting the three optional requirements preserves the central profile')
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for system in ['ck31', 'peres33']:
        check(system)
