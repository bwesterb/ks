"""Generate residue orders for 057zd. Write them to stdout."""
from itertools import combinations
from sys import argv


def orders(s):
    """s anchored slots, n singleton groups in increasing residue order."""
    n = 15 - s

    def fill(t, unused, bases):
        if t == 5:
            assert not unused
            yield bases
            return
        if t < s:
            # One slot n+t at the origin of the residue order.
            for i, j in combinations(unused, 2):
                if (s+i-t) % 4 != 1 or (j-i) % 4 != 1:
                    continue
                if t == 4 and i < bases[0][1]:
                    continue  # order the two anchors in quadrant zero
                left = [p for p in unused if p != i and p != j]
                yield from fill(t+1, left, bases+[(n+t, i, j)])
        else:
            for i, j, k in combinations(unused, 3):
                if (j-i) % 4 != 1 or (k-j) % 4 != 1:
                    continue
                if t > s and i < bases[-1][0]:
                    continue  # order unanchored triples
                left = [p for p in unused if p not in (i, j, k)]
                yield from fill(t+1, left, bases+[(i, j, k)])

    yield from fill(0, list(range(n)), [])


def emit(lo, hi):
    for h in range(lo, hi+1):
        for s in range(2, 6):
            rows = list(orders(s))
            assert len(rows) == (112, 64, 37, 11)[s-2]
            for bases in rows:
                for joins in combinations(range(15-s), h):
                    print(s, *sum(bases, ()), h, *joins)


if __name__ == '__main__':
    lo, hi = map(int, argv[1:])
    assert 0 <= lo <= hi <= 8
    emit(lo, hi)
