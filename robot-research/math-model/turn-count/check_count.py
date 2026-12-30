"""Small constants, low-ray angular bounds and arithmetic of 040b."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'flat-winners'))
from check_33 import A, B, K, EPS, single
from check_centres import quarter
from enclosures import S, f, pi

# Key = z,m,q. Value = allowance including surcharges.
centres = {
    (0, 0, 0): 6300,
    (0, 1, 0): 301600,
    (0, 1, 1): 267500,
    (0, 2, 0): 389000+2*34100,
    (0, 2, 1): 410000+51400,
    (0, 2, 2): 528525,
    (0, 3, 0): 452500+3*34100,
    (0, 3, 1): 578000,
    (0, 4, 0): 648000,
    (1, 0, 0): 180124,
    (1, 1, 0): 371000+34100,
    (1, 1, 1): 396000,
    (1, 2, 0): 473000+2*34100,
    (1, 2, 1): 562500,
    (1, 3, 0): 618000,
}


def angles():
    assert (A, B, K, EPS) == (155524, 26240, 57500, 10)
    assert (2*f(pi/4)-f(pi/2)).hi*10**7 <= A*S
    assert (3*f(pi/6)-2*f(pi/4)).hi*10**7 <= B*S
    assert (2*f(pi/8)-f(pi/4)).hi*10**7 <= B*S
    m, cap = 2, 469875
    assert ((4+m)*f(2*pi/(4+m))-4*f(pi/2)).hi*10**7 <= cap*S
    # The one-blocker centre bound uses the sharper one-arc estimate.
    assert (3*f(pi/3)-2*f(pi/2)).hi*10**7 <= 234938*S
    for r, add in [(1000, 0), (1037, 34100), (1055, 51400)]:
        single(2048, r, 1000, A+add)
    quarter(160, 1055, 2, 2, 280416)


def allowances():
    max_fee = 15675+2*1200*Q(245, 64)
    assert 30000+15675+2*1200*Q(35, 8) <= K
    common = min(2*A-A-B, 2*A+34100-280416)
    assert common > 10000+2*max_fee
    for m, cost in [(3, max(348400, 382500-34100, 399800-51400, 416600-68200)),
                    (4, max(396000, 430150-34100)),
                    (5, 396000+B+15675+1200*Q(245, 64))]:
        assert cost <= 2*A+(m-2)*(B+11300)+(m-3)*10000

    for z in range(2):
        for m in range(5-z):
            for q in range(min(m, 4-z-m)+1):
                k = z+m+q
                adjusted = centres[z, m, q]-55040*m-Q(9225, 4)*q
                change = adjusted-(431120 if z else 389680)
                if k == 4:
                    limit = 21760 if z else 38160
                elif z and (q or k <= 2):
                    limit = -81060
                elif k <= 2:
                    limit = -42560
                else:
                    limit = -40666 if q else 0
                assert change <= limit, (z, m, q)


def count():
    for w, s, E, extra in [(4, 0, 33, 2*38160), (4, 1, 33, 43520-40666),
                           (4, 2, 32, 0), (3, 0, 33, 38160), (3, 1, 32, 43520)]:
        private = 33-2*w
        base = (389680*(w-2*s)+431120*2*s)
        cap = (2*private*A+(2*E-2*private)*(B+21300)-10000*private+660
               + 1200*(Q(231, 8)-2*E*Q(77, 64)) + 7500*(55-w-s-E))
        margin = 10**7-cap-base
        print('w', w, 's', s, 'E', E, 'margin', margin, 'max change', extra)
        assert margin > extra


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    angles()
    allowances()
    count()
