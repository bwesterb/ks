"""Which pivots are in every alternating path in note 060h?"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'base-types'))
from profiles import bits, graph, rows
import cubic


def colours(g, bases, v):
    """Proper colourings after deleting v, modulo colour permutations."""
    frame = next(f for f in bases if not f & v)

    def visit(left, classes):
        if not left:
            yield classes
            return
        x = min(bits(left), key=lambda x: sum(not g[x] & a for a in classes))
        for i, a in enumerate(classes):
            if not g[x] & a:
                yield from visit(left ^ x, classes[:i] + (a | x,) + classes[i+1:])

    yield from visit(sum(g) ^ v ^ frame, tuple(bits(frame)))


def distance(g, bases, a, b, horizontal=0, avoid=0):
    """Minimum number of forward contacts, or None if no path.

    Avoid a pivot, retaining every constraint. A horizontal pivot on
    a Q path is used by the choice of a first or last singleton basis.
    """
    sources = goals = 0
    back = {}
    for f in bases:
        x, y = f & a, f & b
        assert x or y
        assert x.bit_count() <= 1 and y.bit_count() <= 1
        if x and y:
            back[y] = back.get(y, 0) | x
        elif not f & horizontal & avoid:
            sources |= x
            goals |= y

    wave = sources & ~avoid
    seen = 0
    length = 0
    while wave:
        across = 0
        for x in bits(wave):
            across |= g[x] & b & ~avoid
        length += 1
        if across & goals:
            return length
        seen |= wave
        wave = 0
        for y in bits(across):
            wave |= back.get(y, 0)
        wave &= ~(seen | avoid)
    return None


def closure(g, known):
    """Use only the two-neighbour rule in the actual graph."""
    while True:
        old = known
        for x in g:
            if (g[x] & known).bit_count() >= 2:
                known |= x
        if known == old:
            return known


def six(g, bases, v, classes):
    h = g[v]
    off = [f for f in bases if not f & v]
    for i, j in combinations(classes, 2):
        for bs, a, b, horizontal in ((bases, i, j, 0), (off, j & ~h, i & ~h, h)):
            k = distance(g, bs, a, b, horizontal)
            assert k is not None
            if horizontal:
                assert all(f & i & h for f in bs if not f & b)
                assert all(f & j & h for f in bs if not f & a)
            else:
                assert k >= 2
            forced = v
            for u in g:
                if distance(g, bs, a, b, horizontal, u) is None:
                    forced |= u
            yield 2*k + (3 if horizontal else 1), forced


def check(name):
    g, bases, _ = cubic.system() if name == 'cubic39' else graph(name)
    assert not any(rows(g, bases))
    all_rays = sum(g)
    poles = 0
    stats = Counter()
    for v in g:
        found = False
        for c in colours(g, bases, v):
            found = True
            results = list(six(g, bases, v, c))
            lengths, forced = zip(*results)
            union = v
            for m in forced:
                union |= m
            whole = [closure(g, m) == all_rays for m in forced]
            assert any(whole[::2]) and any(whole[1::2])
            assert all(closure(g, x | y) == all_rays for x, y in combinations(forced, 2))
            least = min(m.bit_count() for m, good in zip(forced, whole) if good)
            stats[union.bit_count(), sum(whole), least, lengths] += 1
        poles += int(found)

    def span(xs):
        t = list(xs)
        return min(t), max(t)

    report = (poles, sum(stats.values()),
              span(l for *_, lengths in stats for l in lengths[::2]),
              span(l for *_, lengths in stats for l in lengths[1::2]),
              span(u for u, *_ in stats), span(h for _, h, _, _ in stats),
              span(s for _, _, s, _ in stats))
    print(name, report)
    return report


if __name__ == '__main__':
    expected = {
        'ck31': (5, 16, (7, 13), (7, 17), (21, 28), (5, 6), (4, 7)),
        'peres33': (3, 48, (11, 21), (7, 13), (33, 33), (5, 5), (11, 11)),
        'cubic39': (3, 102, (5, 21), (7, 15), (29, 35), (4, 6), (6, 7)),
    }
    for system, answer in expected.items():
        assert check(system) == answer
