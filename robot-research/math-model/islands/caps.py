"""One-sided cap discrepancy, notes 039d and 039e. Standard Python 3."""
from fractions import Fraction as Q
from math import comb, ceil

import harmonic_overlap as H

# d, a, b and coefficients of P_2 through P_{2l}. The polynomial
# in the averaging direction is d + sum h_i P_{2i}.
SHORT = 106, Q(112, 100), -13, (-19, -163, 49, 36)
LONG = 629, Q(235, 100), Q(-1168, 100), (-36, -214, -15, -338, 72, -197, 100)
RT2 = Q(H.RT2, H.S)
RHO_LO, RHO_HI = 1 - Q(H.RT2+1, 2*H.S), 1 - RT2/2

# Coefficients in order P_0,P_2,... . At ten occurrences
# shorten to degree 10. For the last three rows use degree 54.
SMALL = [Q(t, 10**6) for t in (84370, 155466, 0, 17936, 0, 4270)]
LARGE = [Q(t, 10**10) for t in (
    857396258, 1562057092, 41358266, 192908205, 10986758, 70296428,
    3193528, 35523008, 643672, 21338381, 0, 14281548, 0, 10151057,
    16090, 7357142, 0, 5260712, 0, 3551749, 0, 2258352, 0, 1344521,
    0, 702332, 0, 254579)]
MIDDLE = [H.U+H.V/3, 2*H.V/3] + [dict(zip(H.L, H.A)).get(l, 0)
                                   for l in range(4, 31, 2)]


def legendre(i):
    """Coefficients of P_{2i}(sqrt(x)), in order of increasing powers."""
    l = 2*i
    return [Q((-1)**j*comb(l,j)*comb(2*l-2*j,l), 2**l)
            for j in range(i,-1,-1)]


def poly(coeff):
    p = [Q(0)]*len(coeff)
    for i, t in enumerate(coeff):
        for j, u in enumerate(legendre(i)):
            p[j] += t*u
    return p


def integral(i):
    # sqrt(2) times the integral of P_{2i}(t) from c to 1.
    assert i > 0
    return -sum(t/((2*j+1)*2**j) for j,t in enumerate(legendre(i)))


def kernel(data):
    d,a,b,h = data
    H.certify_positive(H.controls(poly([d, *h]))[0])
    q = poly([0] + [t*integral(i+1) for i,t in enumerate(h)])
    for x, bound in ((0,a), (Q(1,2),b)):
        p = H.transform(q, x, Q(1,2))
        p[0] -= bound
        H.certify_positive(H.controls(p)[0])
    assert a > b


def lower(w, m, data):
    d,a,b,h = data
    return (w*a - d*(w - (w-m)*RT2))/(a-b)


def check_lens(coeff):
    assert min(coeff) >= 0 and sum(coeff) < RHO_LO
    p = poly(coeff)
    return H.certify_lens(*H.controls([u for t in p for u in (t,Q(0))][:-1]))


def variance(w, D, coeff):
    return w*w*(coeff[0]-RHO_HI**2) + D*(RHO_LO-sum(coeff))


def prove(w, m, k, coeff):
    assert m-1 < w*RHO_LO < w*RHO_HI < m
    assert lower(w,m,LONG) > k-1 or lower(w,m,SHORT) > k-1
    v = variance(w, w, coeff)
    upper = (m-w*RHO_LO)*(w*RHO_HI-k)
    assert v > upper, (w, v, upper)
    print(w, m, k, H.floor_scaled(v), ceil(upper*10**6))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for data in (SHORT,LONG):
        kernel(data)
    for q in (SMALL,MIDDLE,LARGE):
        print('lens intervals', check_lens(q))
    for row in [(10,3,1,SMALL),(17,5,2,MIDDLE),(34,10,4,MIDDLE),
                (58,17,9,MIDDLE),(75,22,11,LARGE),(99,29,17,LARGE),
                (116,34,18,LARGE)]:
        prove(*row)
    assert lower(27,8,SHORT) > 1 and lower(30,9,SHORT) > 0
    print('All checks passed.')
