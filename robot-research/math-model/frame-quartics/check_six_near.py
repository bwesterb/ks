"""Source and azimuth bounds near the extremal angle for six bases (101zf,g)."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path

import check_six_regular as regular
from check_six_forced import pair_bounds
import six_overlap as two

assert __debug__
HERE = Path(__file__).resolve().parent
P0, P1 = F(738, 1000), F(739, 1000)
RA = F(19, 40)
RATIOS = {
    0: (55, 70), 1: (90, 120), 2: (220, 280), 5: (0, 47),
    6: (136, 150), 7: (120, 135), 8: (70, 100), 10: (250, 1000),
}


def exclusions():
    # Keep one of pairs 2,...,5 at its original source. Replace the others.
    roots = [(F(0), F(1, 8))]*2
    for i, t in [(2, (F(1, 6), F(3, 4))), (2, (F(3, 4), F(1))),
                 (3, (F(0), F(5, 6))), (4, (F(0), F(5, 6))),
                 (5, (F(0), F(5, 6)))]:
        word = "..ABBB"
        word = word[:i]+"."+word[i+1:]
        yield word, roots+[t], None
    # Now all six pairs are in their original positions.
    limits = [(F(0), F(1, 6))]*3+[(F(5, 6), F(1))]*3
    for j in RATIOS:
        yield "......", limits, j


def verify(lines):
    assert P0 == regular.BOUND
    for word, limits, j in exclusions():
        op, label, slot, *data = next(lines).split()
        assert (op, label, slot) == ("L", word, str(j if j is not None else -1))
        d, X, Y, zeros, _, R, _ = regular.projected(two.PAIRS, two.CONTACTS, word, -1)
        assert len(limits) == len(R)
        positive = list(pair_bounds(R, limits))
        if j is not None:
            def at(k):
                return two.sub(two.mul(Y[1][j], 100), two.mul(Y[0][j], k))

            l, u = RATIOS[j]
            positive.append((10000, [(1, at(l), at(u))]))
        regular.leaf(False, d, X, zeros, positive, *map(int, data))
    assert next(lines, None) is None


def geometry():
    def bounds(j):
        a, b = RATIOS[j]
        return F(a, 100), F(b, 100)

    # Positive horizontal product, by multilinearity.
    for i, j in [(0, 2), (0, 6)]:
        for p, r, s in product((P0, P1), bounds(i), bounds(j)):
            assert 1+r*s > p*(r+s)
    for i in [1, 7]:
        l, u = bounds(i)
        assert P1 < l < u < 1/P1
    assert bounds(0)[1] < P0 and bounds(8)[1] <= 1
    assert bounds(2)[0] > 1/P0 and bounds(6)[0] > 1/P0
    assert 0 < bounds(5)[1] < RA < P0
    assert bounds(10)[0] > (1-RA*P0)/(P0-RA)


if __name__ == "__main__":
    with (HERE / "six_near.txt").open() as cert:
        verify(cert)
    geometry()
    print("five source exclusions, eight ratio intervals, quadrant inequalities")
