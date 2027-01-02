"""Exact integer checks and the Conway--Kochen control in 107zi."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "base-types"))
from profiles import graph, rows


def polynomial():
    # Coefficients in ascending powers of t^2.
    kernel = (0, 0, 12, -107, 280, -176)
    mass = sum(Q(l, 2*n+1) for n, l in enumerate(kernel))
    assert mass == Q(701, 315)
    integral = [Q(0)]*6
    constant = [Q(0)]*6
    for n, l in enumerate(kernel):
        for j in range(n+1):
            scale = Q(l * comb(2*n, 2*j)*comb(2*j, j), 4**j)/mass
            for k in range(j+1):
                e = n-j+k
                v = scale * (-1)**k * comb(j, k) / (2*e+1)
                for h in range(j+1):
                    w = v * (-1)**h * comb(j, h)
                    integral[n-j+h] += w / 2**e
                    constant[n-j+h] += w
    assert constant == [1, 0, 0, 0, 0, 0]
    assert [358912*v for v in integral] == [
        502993, -336105, -662130, 1827210, -2055375, 744975]
    linear = [Q(140, 99), -Q(140, 99)*Q(11, 13)] + [0]*4
    q = [461919744*(a-b) for a,b in zip(linear, integral)]
    assert q == [5867849, -120157345, 852161310,
                 -2351619270, 2645267625, -958782825]
    for a,b in [(0,2), (2,8), (8,9), (9,16)]:
        c = [0]*6
        for i,v in enumerate(q):
            for j in range(i+1):
                for h in range(6-i):
                    c[j+h] += (v*16**(5-i)*comb(i,j)*a**(i-j)
                               * b**j * comb(5-i,h))
        print(a, b, min(c))
        assert min(c) > 0


def control():
    g, bases, _ = graph("ck31")
    assert len(bases) == 17 and not any(rows(g, bases))
    singles = {s for f in bases for s in rows(g, [b for b in bases if b != f])}
    assert len(singles) == 66
    r = {x: sum(bool(b & x) for b in bases) for x in g}
    assert Counter(r.values()) == {1:18, 2:8, 3:3, 4:2}
    for size, total, failures in [(1,31,0), (2,394,0), (3,2696,702)]:
        c = Counter()
        for a in combinations(g, size):
            if any(g[x] & y for x,y in combinations(a, 2)):
                continue
            t = 17 - sum(r[x] for x in a)
            z = sum(a)
            c[t, any((s & z) == z for s in singles)] += 1
        print(size, sorted(c.items()))
        assert sum(c.values()) == total
        assert sum(m for (_, ok), m in c.items() if not ok) == failures
        if size == 3:
            assert c[9,False] == 10 and c[8,False] == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions")
    polynomial()
    control()
