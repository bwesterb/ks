"""057zzbs. Check the non-three-colourable sides with a copy of p.
Print a partial labelling for each surviving set of marked endpoints.
"""
from itertools import combinations, product
from pathlib import Path
import sys

from three_separation import selections

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'three-colours'))
from seventeen import graph, Y, extra


def verify():
    tested = left = 0
    out = set()
    for label in ('0000', '0001', '0011', '0012', '0022', '0120'):
        g = graph(Y+extra(tuple(map(int, label))))
        bits = [1 << i for i in range(17)]
        low = sum(b for b, q in zip(bits, g) if q.bit_count() <= 3)
        assert low == sum(bits[13:])
        assert all(g[i].bit_count() == 2 for i in range(13, 17))
        rows = list(selections(g, 0))

        for i in range(13, 17):
            p = bits[i]
            yes = [s for s in rows if s & p]
            no = [s for s in rows if not s & p]

            def pairs(hits):
                return [a | b for a, b in combinations(bits, 2)
                        if not ((a | b) & p) and all(t & (a | b) for t in hits)]

            # No single endpoint distinct from p hits all its selections.
            assert all(any(not s & b for s in yes) for b in bits if b != p)
            present, absent = pairs(yes), pairs(no)

            # Uncovered p on the other side. Three pairs hit all no rows.
            for a, b, c in product(absent, repeat=3):
                marks = a | b | c
                if low & ~(marks | p):
                    continue
                assert any(not s & marks for s in yes)

            # Covered p on the other side. One pair for yes, two for no.
            for a, b, c in product(present, absent, absent):
                marks = a | b | c
                if low & ~(marks | p):
                    continue
                tested += 1
                if any((s & marks).bit_count() == 1 and (s & marks & g[i])
                       for s in no):
                    continue
                left += 1
                mask = marks | p
                lab = next((x & mask, y & mask, z & mask)
                           for x, y, z in product(yes, no, no)
                           if ((x | y | z) & mask) == mask and
                           not ((x & y | x & z | y & z) & mask))
                out.add((p, *lab, *g))

    assert (tested, left, len(out)) == (14, 2, 1)
    for row in sorted(out):
        print(*row)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
