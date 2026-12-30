"""Directed constants, coefficient arithmetic and degree counts for 046b."""
from functools import lru_cache
from math import isqrt
from pathlib import Path
import runpy
import sys
import backup as bk

threshold = Path(__file__).resolve().parents[1] / 'threshold'
sys.path.insert(0, str(threshold))
cand = runpy.run_path(str(threshold / 'check.py'))
A, R, UNIT, S, Q = bk.A, bk.R, bk.UNIT, bk.S, bk.Q
K = 145450
R1 = 48280
V = 17*A+8*446582-25*(K+R1)
DEN = 25*R+V


@lru_cache(None)
def bad(k):
    # The whole folded azimuth has density 2/pi. Use the same trapezoid
    # rule as 046 with constant height, keeping only the threshold M >= b.
    t = bk.pi*k/bk.ANGLE
    c, s = bk.cos(t), bk.sin(t)
    floor = [bk.H((bk.C[u]+s*bk.C[Q//2-u])/c).lo for u in bk.us]
    top = bk.W[0].hi
    v = [max(0, top-b) for b in floor]
    w = [max(0, top-b) for b in bk.L]
    total = sum(min(a+b, d+e) for a, b, d, e in zip(v, v[1:], w, w[1:]))
    return bk.ceil(UNIT*total, Q*S)


def angular():
    # The candidate intersection function h is sampled at i*pi/(4N).
    h = cand['make_h']()
    n, h0 = cand['N'], cand['h0']
    assert UNIT*h0.hi <= 2*446582*S
    assert UNIT*h[n].lo >= 323600*S
    assert UNIT*(h0/2-h[n]).hi <= 122963*S
    assert UNIT*((3*bk.sqrt(2)-4)/16*8/25).hi <= 48530*S
    k = bk.ceil(4*n, 10)
    assert UNIT*(h0-h[k]-h[2*n-k]).hi <= 2*84500*S
    assert UNIT*(bk.f(bk.pi/10)+bk.f(2*bk.pi/5)-bk.F90).hi <= 101100*S

    intervals = [(bk.ANGLE//10, bk.ANGLE//4)]
    margin, count, width = UNIT, 0, bk.ANGLE
    while intervals:
        i, j = intervals.pop()
        rem = 2*A+16000-2*bk.single(j)-bad(i)
        if rem >= 0:
            margin = min(margin, rem)
            count += 1
            width = min(width, j-i)
        else:
            assert j-i >= 2, (i, j, rem)
            mid = (i+j)//2
            intervals.extend([(i, mid), (mid, j)])
    print('folded-angle intervals', count, 'minimum width', width, 'margin', margin)

    assert 25*R1 == 17*R
    assert 17*A+8*122963 <= 25*K
    assert 17*101100+8*84500 <= 25*(K-R1)
    assert 25*(K-2540) >= 8*446582
    assert 25*2*K - 8*(2*446582-323600) >= 17*159000
    assert 159000-16000 >= 2*R


def coefficients():
    assert V == 1373314 and DEN == 3148314
    # Coefficients in E, p, H, W, L, o, c00, c10, c11 order.
    expected = [416070, -116381, -116017, 299300, 65092, 27361, -10, -5, -9008]
    coeff = [V*2*(A+R)+R*50*(K+R1), -V*2*R-R*50*R1,
             -V*(129284+R)-R*25*(2540+R1),
             (V+17*R)*2*A+R*16*122963, (V+17*R)*79420, R*25*48530,
             -(V+17*R)*13, -(V+17*R)*7, -(V+17*R)*10992]
    assert [bk.ceil(t, DEN) for t in coeff] == expected
    print('rounded coefficients', expected)


def topological(w, n, T, E, odd, k):
    # Test E one below the claim. S = n1+n2 = 2w-W and L <= S.
    p = n-w
    def excess(s, ell):
        return 416070*E+299300*(2*w-s)+65092*ell+27361*odd-116381*p-UNIT
    assert excess(k+1, k+1) < 0
    cases = []
    for s in range(k+1):
        for a in range(s+1):
            b = s-a
            c, rem = divmod(2*w-a-2*b, 3)
            if rem or min(c, w-a) < 0:
                continue
            t = b+c
            if 4*(w-a)**2 > t*t*(t-1):
                continue
            # The induced subgraph on c cubic vertices has girth >= 5.
            high = isqrt(c*c*(c-1))//2
            if 1 <= c <= 4:
                high = min(high, c-1)
            low = w-3*c+high
            ell = low+min(low, a//2)
            cases.append((a, b, c, ell, excess(s, ell)))
            if (t, w-a) not in [(8, 10), (9, 12)]:
                assert excess(s, ell) < 0
    print(n, T, 'next s margin', -excess(k+1, k+1), 'cases', cases)


def counts():
    for k, e in [(2, 7), (3, 9), (4, 11), (5, 13)]:
        v = e+1-k
        assert 4*e*e > v*v*(v-1)
    # w, n, T, E to exclude, odd-cycle bound, largest s requiring a case.
    for row in [(7, 29, 12, 23, 1, 5), (6, 30, 12, 25, 1, 5),
                (10, 29, 13, 18, 2, 5), (9, 30, 13, 20, 2, 5),
                (13, 29, 14, 12, 8, 4), (12, 30, 14, 14, 8, 4)]:
        topological(*row)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    angular()
    coefficients()
    counts()
