"""Island expansion estimates. Use Python 3 and leave assertions enabled."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from enclosures import S, interval, sqrt, cos, sin, asin, pi

F = interval(20529465)/10**9
assert (interval(1)/4 - 3*asin(interval(1)/3)/(pi*sqrt(2))).hi < F.lo

# 039b, in order (12,30), (12,29), (13,30), (14,30), (15,30), (16,30).
LOWER = [interval(n)/10**6 for n in (574874, 578697, 462477, 351253, 240898, 131203)]



def floor(x):
    assert x.lo//S == x.hi//S
    return x.lo//S


def ceiling(x):
    return -((-x.lo)//S)


def cost(a, b, sn, cs):
    # Concavity, total mass above a, each part at most b.
    def g(x):
        return 1 - (1-x)*cs + sqrt(x*(2-x))*sn
    k = floor(a/b)
    rem = a - k*b
    assert rem.lo > 0
    return k*g(b) + g(rem)


def lens(r):
    # Bound using the chord of asin, then a geometric tail.
    s = sin(2*r)
    assert 0 < s.lo and s.hi < S
    avg = sum(2*s**k / ((2*k+1)*(2*k+3)) for k in range(24))
    avg += 2*s**24/49/51/(1-s)
    return 2*r*sqrt(s)*avg/pi


def stats(a, r):
    sn, cs = sin(r), cos(r)
    e = cost(a, F, sn, cs)
    m = floor(e)
    pairs = ceiling((m*e - interval(m*(m+1))/2)/lens(r))
    cover = 0
    while (a - cover*F).lo > 0 and cost(a - cover*F, F, sn, cs).lo >= S:
        cover += 1
    component = 1
    while True:
        b = component*F
        if b.hi >= a.lo:
            break
        if (1 - (1-b)*cs + sqrt(b*(2-b))*sn).hi > S//2:
            break
        if cost(a, b, sn, cs).lo < S:
            break
        component += 1
    return m+1, pairs, cover, component


def check_areas():
    import higher
    cases = [(12,30), (12,29), (13,30), (14,30), (15,30), (16,30)]
    for (t, b), a in zip(cases, LOWER, strict=True):
        assert higher.lower(t, 9*t-2*b) * S > a.hi


if __name__ == '__main__':
    check_areas()
    for r in (pi/45, asin(interval(1)/3)/4, pi/30, pi/24,
              asin(interval(2)/3)/4, pi/12):
        print('distance and lens', (2*r*180/pi).hi/S, lens(r).hi/S)
        print('clique, pairs, cover, component')
        print([stats(a, r) for a in LOWER])

    # For 45 degrees we need only the total expanded area.
    r = pi/8
    print('16 bases, 45 degrees', cost(LOWER[5], F, sin(r), cos(r)).lo/S)
    assert cost(LOWER[5], F, sin(r), cos(r)).lo > S
