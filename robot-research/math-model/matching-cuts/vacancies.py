"""090d. Enumerate overlaps or check a matching vacancies.cpp log."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys

SIZES = ('11233333', '12223333', '22222333')


def symmetries(s):
    """Permute groups of like sizes, tabulating the action on all masks."""
    pools = [[i for i in range(len(s)) if s[i] == v] for v in sorted(set(s))]
    assert tuple(sorted(s)) == s
    for px in product(*(permutations(p) for p in pools)):
        p = sum(px, ())
        yield [sum(1 << p[i] for i in range(len(s)) if m >> i & 1)
               for m in range(1 << len(s))]


def extendible(shared, new):
    # Two distinct bases cannot share two rays.
    if any((new & x).bit_count() > 1 for x in shared):
        return False
    neighbours = [x for x in shared if new & x]
    for x, y in combinations(neighbours, 2):
        if x & y & new:
            continue
        if x & y:
            return False  # triangle across groups
        if any(x & z and y & z for z in shared):
            return False  # four-cycle
    return True


def shapes(s):
    sym = list(symmetries(s))
    possible = [j for j in range(1, 1 << len(s)) if j.bit_count() >= 2]
    seen = set()

    def visit(shared, rem, budget):
        private = [1 << i for i, count in enumerate(rem) for _ in range(count)]
        yield tuple(sorted(shared + tuple(private)))
        if not budget:
            return
        for mask in possible:
            cost = mask.bit_count()-1
            if cost > budget or any(r == 0 and mask >> i & 1
                                    for i, r in enumerate(rem)):
                continue
            if not extendible(shared, mask):
                continue
            after = tuple(sorted(shared + (mask,)))
            if after in seen:
                continue
            seen.update(tuple(sorted(p[y] for y in after)) for p in sym)
            left = [r - (mask >> i & 1) for i, r in enumerate(rem)]
            yield from visit(after, left, budget-cost)

    yield from visit((), s, 5)


def main():
    report = iter(Path(sys.argv[1]).read_text().splitlines()) if sys.argv[1:] else None
    for s in SIZES:
        counts = Counter()
        a = b = 0
        for u in shapes(tuple(map(int, s))):
            assert sum(x.bit_count() for x in u) == 19
            counts[19-len(u)] += 1
            if report is None:
                print(s, len(u), *u)
            else:
                h, n, z, p, q, rows = next(report).split()
                assert h == s and int(n) == len(u) and z == '20'
                a += int(p)
                b += int(q)
        print(s, *(counts[k] for k in range(6)), a, b, file=sys.stderr)
    if report is not None:
        assert not list(report)


if __name__ == '__main__':
    main()
