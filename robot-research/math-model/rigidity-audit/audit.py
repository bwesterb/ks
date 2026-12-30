"""Reconcile the independent word model with 024c-e and actual rational frames."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

from bounds import exponents, factors
from words import geometry, placements, words

sys.path.append(str(Path(__file__).resolve().parents[1]/'single-centre'))
import paths
import sectors


def compare():
    total = 0
    for g, half, cap in product(range(3), (False, True), (4, 5, 6)):
        for axes, turns in placements(g, half):
            side = int(g == axes[1] and turns[3] == 2)
            data = {''.join(map(str, w)): (eq, v)
                    for w, eq, v, _ in words(g, half, axes, turns, cap)}
            assert data == sectors.words(axes[:3], g, side, half, cap)
            total += len(data)
    for order in paths.ORDERS:
        h, d = geometry(-1, order, (0, 3, 2))
        old_h, old_d = paths.parameters(order)
        assert [x[:6] for x in h] == old_h
        assert all(d[k][:6] == v for k, v in old_d.items())
    print(total, 'word records agree, and all 024c parameters agree')


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def turn(p, n=1):
    x, y = p
    for _ in range(n):
        x, y = -y, x
    return x, y


def frames():
    tests = 0
    for a, b, x in product(range(1, 13), range(1, 25), (Q(1, 5), Q(1, 3), Q(3, 4))):
        a, b = Q(a, 6), Q(b, 6)
        scale = a*b-1
        if scale <= 0:
            continue
        z = [(scale, 0), (-1, a), (-1, -b)]
        h = [dot(p, p)/scale for p in z]
        if h != sorted(h):
            continue
        assert all(dot(p, q) == -scale for p, q in combinations(z, 2))
        c = [1/(1+k) for k in h]
        assert sum(c) == 1
        half = h[0] == 1
        r, t = c[1]/c[0], c[2]/c[1]
        for g in range(3):
            u, w = z[(g+1) % 3], z[(g+2) % 3]
            tangent = -dot(u, w)/dot(turn(u), w)
            d = tuple(i+x*tangent*j for i, j in zip(u, turn(u)))
            slopes = [*z, d]
            vals = [sum(k*r**i*t**j*x**p for (i, j, p), k in f.items())
                    for f in factors(g, half)]

            def exact(e):
                return prod(alpha**power for alpha, power in zip(vals, exponents(g, half, e)))

            for axes, turns in placements(g, half):
                line = [turn(slopes[i], n) for i, n in zip(axes, turns)]
                roots, steps = geometry(g, axes, turns)
                assert [exact(e) for e in roots] == [h[i] for i in axes[:3]]
                for (i, j), e in steps.items():
                    p, q = line[i], line[j]
                    assert dot(p, q) > 0
                    assert exact(e)*dot(p, p)*dot(q, q) == dot(p, q)**2
                tests += 1
    print(tests, 'rational placements agree in sign and squared cosine')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    compare()
    frames()
