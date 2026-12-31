"""One-failure caps through fourteen bases. Exact constants in 039e."""
from fractions import Fraction as Q
import caps
from caps import H

F = Q(20529465, 10**9)
C = (caps.RT2/2, Q(H.RT2+1, 2*H.S))
G = 3*C[1]-2

# Prescribe a one, a zero, two zeros, or a one with a nearly perpendicular zero.
COUNTS = {
    11: (6,19,9,4),
    12: (4,15,6,2),
    13: (2,11,4,0),
    14: (0,7,2,0),
    15: (0,3,0,0),
}

D = Q(10004, 10000)
WEIGHTS = [Q(t, 10**7) for t in (
    22598640, 2364709, -1330310, -5956553, 2849557, 16019264,
    -8063778, -17673712, 5395961, 8603506, -1877488, -2085515)]


def mass(t, case):
    cost = 1-5*C[0]/4
    assert case < 3
    return 2-t*G-(C[1]/2, cost, 2*cost)[case]


def capacity(a, case):
    return (3*a-a**3)/2 if case == 1 else 1-(1-a)**3


def count():
    for t, row in COUNTS.items():
        for case, n in enumerate(row):
            if n and case == 3:
                for j, v in [(n, 220), (1, 775 if t == 11 else 511)]:
                    a = 1 + capacity((j-1)*F,case) - (2-t*G)
                    assert 0 < a*a < (3*C[0]/4)**2*(1-Q(v,1000)**2)
            elif n:
                assert capacity((n-1)*F,case) < mass(t,case)
        print(t, row)


def check_fourteen():
    p = caps.poly([D, *WEIGHTS])
    lo = H.certify_positive(H.controls(p)[0])
    p[0] -= 5
    hi = H.certify_positive(H.controls([-v for v in p])[0])
    coeff = [0] + [v*caps.integral(i+1) for i,v in enumerate(WEIGHTS)]
    z, den = H.controls(caps.poly(coeff))
    bound = -4749
    triangles = H.triangle(z,z,z,den,bound)
    bonus = sum(coeff) + 14*Q(bound,10**6)
    assert bonus > 0
    gain = D*(1 + caps.RHO_LO - 14*G) + C[0]*bonus
    assert gain > Q(2188,10**7)
    print('K lower, K upper, triangles, gain in 10^-7',
          lo, hi, triangles, int(gain*10**7))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    count()
    check_fourteen()
