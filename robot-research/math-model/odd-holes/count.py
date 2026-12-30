"""Induced odd cycles on the two examples in 047b. Optional illustration for 052."""
from collections import Counter
from pathlib import Path
import runpy

READ = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                          'one-generator' / 'examples.py'))['read']


def holes(g):
    # The least vertex a starts the cycle, with its smaller cycle
    # neighbour b first. The forbidden set rules out chords to the
    # interior of the path. Its ends are tested separately.
    def extend(path, forbidden):
        a, b = path[:2]
        x = path[-1]
        for y in g[x] - forbidden:
            if y in g[a]:
                if len(path) >= 4 and len(path) % 2 == 0 and b < y:
                    yield frozenset(path+[y])
            else:
                yield from extend(path+[y], forbidden | g[x] | {y})

    for a in range(len(g)):
        for b in g[a]:
            if b > a:
                yield from extend([a, b], set(range(a+1)) | {b})


def example(name):
    _, g = READ(name+'.txt')
    rows = list(holes(g))
    assert len(set(rows)) == len(rows)
    for h in rows:
        assert len(h) >= 5 and len(h) % 2
        assert all(len(g[x] & h) == 2 for x in h)
    print(name, 'holes by length', sorted(Counter(map(len, rows)).items()))
    counts = [sum(v not in h and not (h & n) for h in rows) for v, n in enumerate(g)]
    print('total', len(rows), 'after neighbourhood', min(counts), max(counts))


def disjoint_and_cover(name):
    _, g = READ(name+'.txt')
    rows = sorted(holes(g), key=lambda h: (len(h), sorted(h)))
    n = len(g)
    through = [sum(1 << j for j, h in enumerate(rows) if x in h)
               for x in range(n)]
    meet = [sum(1 << j for j, h in enumerate(rows) if h & c) for c in rows]
    all_holes = (1 << len(rows))-1

    def first(m):
        return (m & -m).bit_length()-1

    packing = []

    def pack(m, chosen, remaining):
        nonlocal packing
        if len(chosen) > len(packing):
            packing = chosen
        if len(chosen)+remaining//5 <= len(packing):
            return
        while m:
            i = first(m)
            pack(m & ~meet[i], chosen+[i], remaining-len(rows[i]))
            m &= m-1

    pack(all_holes, [], n)
    assert len(set().union(*(rows[i] for i in packing))) == sum(
        len(rows[i]) for i in packing)
    cover = list(range(n))
    seen = set()

    def hit(m, chosen):
        nonlocal cover
        if len(chosen) >= len(cover):
            return
        if not m:
            cover = chosen
            return
        # Count disjoint holes greedily as a lower bound on further cost.
        k = len(chosen)
        u = m
        while u:
            k += 1
            if k >= len(cover):
                return
            u &= ~meet[first(u)]
        key = (m, len(chosen))
        if key in seen:
            return
        seen.add(key)
        for x in sorted(rows[first(m)], key=lambda i: -(m & through[i]).bit_count()):
            hit(m & ~through[x], chosen+[x])

    hit(all_holes, [])
    assert all(set(cover) & h for h in rows)
    print(name, 'disjoint', [sorted(rows[i]) for i in packing])
    print('transversal', len(cover), sorted(cover))
    assert (len(packing), len(cover)) == (5, 9)


if __name__ == '__main__':
    for name in ('ck31', 'peres33'):
        example(name)
        disjoint_and_cover(name)
