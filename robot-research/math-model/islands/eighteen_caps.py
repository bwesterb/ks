"""Rational checks for 039j at eighteen bases."""
from fractions import Fraction as Q
from functools import lru_cache

import crossing as C
import harmonic_overlap as H

K = (5882909, 2080764, -7851786, 1219101, -6081196, 2353367, 3213133)
LIMIT = Q(10, 3)
BETA = LIMIT/121
A = 1-2*BETA
B = 2/LIMIT+4*BETA
LENS = 2*(Q(1, 11)+BETA)
AREA = Q(1, 10000)
DIM = (4, 6, 10, 12, 14, 18, 30)
U, V, *COEF = [Q(t, 10**10) for t in (
    26189031, 638868809, 1755336, 68945190, 25653350,
    24336, 8929252, 1927009, 68380)]
RINGS = (43408429, 32210934, 24227563, 15895141, 8141968, 2490942, 106781)
ELO = 18*(3*C.RLO-2)-2
EHI = 18*(3*C.RHI-2)-2


def maximum():
    degrees = H.L
    H.L = tuple(range(0, 13, 2))
    w = [Q(t, 10**7) for t in K]
    w[0] += Q(1, 1000)
    z, den = H.bernstein(w, True)
    p = H.certify_positive(z)
    p += H.certify_positive(tuple(den*1002//1000-v for v in z))
    t = []
    for i, v in enumerate(w):
        a = H.poly([int(j == i) for j in range(len(w))], True)
        t.append(-v*sum(q/(2*j+1)/2**j for j, q in enumerate(a)) if i else Q(0))
    z, den = H.bernstein(t, True)
    H.L = degrees
    lo, hi = H.split(z)
    den <<= len(z)-1
    f, h = 20900, -31420
    a = H.triangle(lo[::-1], lo[::-1], lo[::-1], den, f)
    b = H.triangle(hi, lo, lo, den, h)
    assert (14*f+4*h)*C.RLO/10**6 > w[0]*EHI+Q(1002, 1000)*AREA
    print('maximum', p, a, b)


@lru_cache(None)
def ring(i, m, q):
    """Lower bound scaled by H.M at t = i/m on the ring of cosine q/1000."""
    z = (H.RT2+1)*1000*m-2*H.S*q*i
    x = z*z
    y = (2*H.S)**2*(1000**2-q*q)*(m*m-i*i)
    if x >= y:
        return 0 if z >= 0 else H.M
    # A coarser dyadic grid suffices here. Reusing the same cosines
    # keeps the memory footprint small even with many band tests.
    step = H.M//2**17
    lo, hi = 0, 2**16
    while lo+1 < hi:
        j = (lo+hi)//2
        a, b = H.cos_bounds(j*step)
        if a*a*y >= x*H.S*H.S:
            lo = j
        elif b*b*y <= x*H.S*H.S:
            hi = j
        else:
            break
    return lo*step if z >= 0 else H.M-hi*step


def certify(z, den, i=0, m=1):
    n = len(z)-1
    h = H.lens(i, m)[0] if i else 0
    slope = h-H.lens(i-1, m)[1] if i else 0
    extra = sum(w*min(ring(i, m, q), ring(i, m, q-1))
                for q, w in zip(range(790, 911, 20), RINGS, strict=True))
    comb, opp = C.crossing(i, m)
    cost = Q(B*comb+(A-B)*opp, C.S)-Q(extra, H.M*10**10)
    r = LENS/(H.S*H.M*n)
    a, b = (r*h*n-cost)*den, r*slope*den
    if opp <= C.PRIVATE and all(x <= a+b*j for j, x in enumerate(z)):
        return 1
    assert m < 2**32, (i, m, cost, opp)
    p, q = H.split(z)
    return (certify(p, den << n, 2*i, 2*m)
            + certify(q, den << n, 2*i+1, 2*m))


def finish():
    h = Q(45, 10000)
    assert Q(999800061, 10**9)**2 > Q(2500, 2501)
    assert 1-C.RHI-Q(H.lens(999800061, 10**9)[1], H.S*H.M) > h
    assert Q(999800059, 10**9)**2 < Q(2500, 2501)
    big = Q(4502, 10**6)
    assert 1-C.RLO-Q(H.lens(999800059, 10**9)[0], H.S*H.M) < big
    assert min(COEF) > 0 and min(RINGS) > 0 and A > B > 0
    degrees = H.L
    H.L = DIM
    poly = H.bernstein(COEF, False, U, V)
    H.L = degrees
    print('pair bins', certify(*poly))
    R = Q(sum(RINGS), 10**10)
    base = ((54**2*U+972*V)/2 - LENS*(54*(1-C.RLO))**2/2
            - 54*16*R/2+ELO*(1+ELO)/11+BETA*ELO**2)
    slope = ((LENS*(1-C.RHI)+R-U-V-sum(COEF))/2-BETA*big)

    def score(r):
        return slope*r*r+h*min(r,LIMIT)

    assert slope > 0
    assert all(2*score(r) <= score(r-1)+score(r+1) for r in range(1,54))
    cases = []
    for n in range(30):
        m = min(30-n, (54-n)//2)
        r, v = divmod(54-n, m)
        assert r >= 2
        value = (base+n*score(1)+(m-v)*score(r)+v*score(r+1)
                 - n*(n-1)*Q(C.PRIVATE, 2*C.S))
        cases.append((value,n))
    upper = ((EHI+AREA)*(1+(LIMIT+1)/11)+AREA*(1+BETA)
             + 17*AREA*1000*Q(max(RINGS), 2*10**10))
    x, n = min(cases)
    print('worst', n, 'lower, upper in millionths', int(x*10**6), 1+int(upper*10**6))
    assert x > upper


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    # Keep a bounded cache for the finer lens comparisons too.
    H.cos_bounds = lru_cache(120000)(H.cos_bounds.__wrapped__)
    maximum()
    finish()
