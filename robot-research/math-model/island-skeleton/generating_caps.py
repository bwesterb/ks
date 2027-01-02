"""Bounds for one or two generating caps in 064fa and 064fb. Only rational operations."""
import argparse
from fractions import Fraction as Q

# Lower bounds in 039b at b <= 30, in millionths. At T = 16 the result
# here concerns the nonexceptional condition without asserting generation.
AREA = [574874, 462477, 351253, 240898, 131203]
EXCEPTIONS = [3, 4, 4, 4, 4]
C = Q(707106781187, 10**12)
assert 2*C*C > 1
GAP = 3*C - 2
F = Q(20529465, 10**9)
GAMMA = Q(2825, 10000)
LOSS = 5 * (Q(4941, 10000) - GAMMA)
SAME = Q(154, 1000)


def many(mass, limit):
    # The lower bound on mass is strict.
    return 1 + mass // limit


def counts(seventeen=False):
    assert 2 - 12*GAP - C/2 > 3*3*F
    for t, h in ((10, 4), (11, 3), (12, 1)):
        assert (Q(2*t, 13) - 1)**2 < (1 - h*F/(1-C))**3
    areas = AREA+[41900] if seventeen else AREA
    bounds = [3, 3, 3, 2, 2, 2] if seventeen else EXCEPTIONS
    for t, (area, exceptions) in enumerate(zip(areas, bounds, strict=True), 12):
        a = Q(area, 10**6)
        b = exceptions * F
        g = a - b
        print(t, int(10**6*g), many(g, F), many(g, GAP))
        if t > 14:
            continue
        x = a - 2 + t*GAP
        assert x > 0
        # The lower bound is increasing in a, decreasing in b, also
        # after subtracting SAME*g. Check at min a and max b.
        assert 1 + GAMMA > LOSS
        assert 2*(1+GAMMA)*g - GAMMA - SAME > LOSS*(2*x+b)
        p = (1+GAMMA)*g*g - GAMMA*g - LOSS*(x*x + x*b + b*b)
        assert p > 0
        print('perpendicular', int(10**6*p), many(p, F/2))
        if t < 14:
            q = p - SAME*g
            assert q > 0
            print('distinct misses', int(10**6*q), many(q, F/2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seventeen', action='store_true', help='use 039i, 107zzk and 107zzl as in 064fb')
    counts(parser.parse_args().seventeen)
