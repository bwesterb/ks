"""Bounds in millionths for a single doubled real ray, 107zo."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from enclosures import S, f, interval, pi


def p(d):
    return 1 - d * f(pi / d)


p4, p6 = p(4), p(6)


def line(t):
    return ((6 - t) * p4 + (t - 4) * p6) / 2


def check(t, a, b):
    assert a * S < t.lo * 10**6 <= t.hi * 10**6 < b * S


gamma = line(5) - p(5)
check(gamma, 794, 795)
check(line(4) - line(5), 2623, 2624)
check(30 * line(interval(24) / 5) - 6 * gamma - 9, -885, -884)
check(p(3) - line(3), 4987, 4988)
check(p(7) - line(7), 1530, 1531)
for d2, lo in [(7, 3293), (9, -1378), (10, -1589), (11, -1048)]:
    t = interval(d2) / 2
    check(2 * (p(t) - line(t)), lo, lo + 1)
print("One doubled ray, nine bounds passed")
