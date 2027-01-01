"""Generate lists of repeated supports up to permuting six choices."""
from itertools import permutations, combinations
import sys


def masks(size):
    for group in combinations(range(6), size):
        yield sum(1 << x for x in group)


pairs = tuple(masks(2))
large = tuple(m for d in range(3, 7) for m in masks(d))
images = [tuple(sum(1 << perm[i] for i in range(6) if b >> i & 1)
                for b in range(64)) for perm in permutations(range(6))]


def covers(cost, free=pairs, start=0, blocks=()):
    if len(free) < cost or cost < 0:
        return
    for p in combinations(free, cost):
        yield tuple(sorted(p + blocks))
    for j in range(start, len(large)):
        b = large[j]
        d = b.bit_count()
        rem = tuple(a for a in free if a & b != a)
        if len(free)-len(rem) == d*(d-1)//2:
            yield from covers(cost-d+1, rem, j+1, blocks+(b,))


def representatives(cost):
    seen = set()
    for v in covers(cost):
        if v in seen:
            continue
        seen.update(tuple(sorted(p[b] for b in v)) for p in images)
        yield v


def emit(t):
    for p in range(max(0, 2*t+4-30), 16):
        for v in representatives(p):
            for orphan in range(4):
                n = 2*t+4+orphan-p
                if 26 <= n <= 30:
                    print(n, orphan, len(v), *v)


if __name__ == '__main__':
    emit(int(sys.argv[1]))
