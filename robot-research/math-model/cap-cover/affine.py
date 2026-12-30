"""One-variable angular lower bounds for note 025. Python integers only."""
from bisect import bisect_right
from functools import lru_cache
from math import isqrt

M = 32768  # circle angle unit pi/M
S = 10**20  # fixed-point scale

# Each entry gives the latitude radius (in angle units) and its weight.
GENERAL = [
    (455, 859), (910, 1761), (1365, 2770), (1820, 3773), (2276, 4736),
    (2731, 5620), (3186, 6413), (3641, 7101), (4096, 7646), (4551, 8040),
    (5006, 8258), (5461, 8267), (5916, 8096), (6372, 7699), (6827, 6949),
    (7282, 5934), (7737, 4389), (8192, 1690),
]
TOUCHED = [
    (266, 336), (532, 709), (797, 1137), (1063, 1580), (1329, 2031),
    (1595, 2485), (1860, 2924), (2126, 3373), (2392, 3817), (2658, 4257),
    (2924, 4670), (3189, 5075), (3455, 5520), (3721, 5937), (3987, 6392),
    (4253, 6895), (4518, 7534), (4784, 8537), (5050, 10478), (5316, 16313),
]


@lru_cache(None)
def cos_bounds(k):
    """Integer endpoints enclosing S cos(k pi/M) for 0 <= k <= M."""
    assert 0 <= k <= M
    if k == 0:
        return S, S
    if 2*k == M:
        return 0, 0
    if 2*k > M:
        a, b = cos_bounds(M-k)
        return -b, -a
    a, b = cos_bounds(2*k)
    return isqrt((S+a)*S//2), isqrt((S+b)*S//2)+1


def check(rows, n, slope, intercept):
    """Prove 100000 H(x) >= slope*x - intercept on 0 <= x < 1."""
    assert all(0 < 4*j <= M and w > 0 for j, w in rows)
    # Negative lower cosines increase with angle.
    neg = [-cos_bounds(k)[0] for k in range(M+1)]
    assert neg == sorted(neg)
    rho = cos_bounds(M//4)[1]
    weight = sum(w for j, w in rows)
    worst = None
    for i in range(n):
        # x = i/n. Lower bounds p,q for S sqrt(x), S sqrt(1-x).
        p, q = isqrt(S*S*i//n), isqrt(S*S*(n-i)//n)
        total = 0
        for j, w in rows:
            c, _ = cos_bounds(j)
            s, u = cos_bounds(M//2-j)
            # To ensure t sqrt(x) + sin(r) sqrt(1-x) cos(theta) >= rho
            # require -cos(theta) <= (t sqrt(x) - rho)/(sin(r) sqrt(1-x)).
            # Compute a lower bound for the right side in units of 1/S.
            diff = (c*p - rho*S)*S
            den = u*(q+1) if diff >= 0 else s*q
            assert den > 0
            k = max(0, bisect_right(neg, diff//den)-1)
            total += w*k
        # H is nondecreasing. Test its lower bound against the affine
        # function at the right endpoint (i+1)/n.
        margin = 100000*n*total - M*weight*(slope*(i+1)-intercept*n)
        assert margin >= 0, (i, margin)
        if worst is None or margin < worst[0]:
            worst = margin, i
    print(len(rows), "circles,", n, "cells, least integer margin", worst)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check(GENERAL, 1024, 84800, 115)
    check(TOUCHED, 8192, 103315, 7675)
    assert 6*(100000 - 84800 + 3*115) < 100000
    assert 7*(100000 - 103315) + 16*7675 == 99595
