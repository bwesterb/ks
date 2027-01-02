"""Bounds on arbitrary lists of 27 and 51 rays in 039k. Use Python 3."""
from fractions import Fraction as Q
from functools import lru_cache

import crossing as C
import eighteen_caps as E
import harmonic_overlap as H

# Constant, quadratic monomial and P_4, P_6, ..., P_18.
# Then coefficients for the rings with cosines 0.79, 0.80, ..., 0.92.
DATA = (
    (27, 8,
     (17402618, 418306903, 133909, 48030115, 0, 17810135, 95949,
      5844254, 0, 1124422),
     (22649651, 15822562, 13309450, 11588679, 10016906, 8449479, 6880863,
      5354667, 3931562, 2673323, 1632287, 843200, 316887, 262404)),
    (51, 15,
     (7113843, 208797236, 0, 24493251, 0, 8928711, 35179, 2811356, 0, 514534),
     (0, 1862432, 12961092, 8402771, 6546296, 5301398, 4268425, 3347196,
      2520109, 1796293, 1191504, 718559, 381818, 461947)),
)


@lru_cache(None)
def properties(i, m):
    price = C.crossing(i, m)
    rings = tuple(E.ring(i, m, q) for q in range(790, 921, 10))
    return price, rings


def run(n, limit, terms, weights):
    k = Q(3, 2)
    beta = k/limit**2
    ell = Q(1, limit)+beta
    a, b = 1-beta, Q(1, 2)+2*beta
    u, v, *coef = (Q(w, 10**10) for w in terms)
    assert a >= b >= 0 and min(v, *coef, *weights) >= 0

    def certify(z, den, i=0, m=1):
        d = len(z)-1
        h = H.lens(i, m)[0] if i else 0
        slope = h-H.lens(i-1, m)[1] if i else 0
        (comb, opp), rings = properties(i, m)
        extra = sum(w*val for w, val in zip(weights, rings, strict=True))
        cost = Q(b*comb+(a-b)*opp, C.S)-Q(extra, H.M*10**10)
        r = ell/(H.S*H.M*d)
        y, t = (r*h*d-cost)*den, r*slope*den
        if all(x <= y+t*j for j,x in enumerate(z)):
            return 1
        assert m < 2**32, (i, m)
        l, g = H.split(z)
        return (certify(l, den << d, 2*i, 2*m)
                + certify(g, den << d, 2*i+1, 2*m))

    degrees = H.L
    H.L = tuple(range(4, 19, 2))
    poly = H.bernstein(coef, False, u, v)
    H.L = degrees
    print(n, 'pair bins', certify(*poly))
    h = Q(45, 10000)
    assert Q(999800061, 10**9)**2 > Q(2500, 2501)
    assert 1-C.RHI-Q(H.lens(999800061, 10**9)[1], H.S*H.M) > h
    elo, ehi = limit-n*(1-C.RLO), limit-n*(1-C.RHI)
    assert elo > 0
    score = n*(n-1)*u+(Q(n*n, 3)-n)*v-n*sum(coef)
    price = n*(limit-1)*Q(sum(weights),10**10)
    lower = (n*a*h+score-price
             + ell*(elo**2-(n*(1-C.RLO))**2+n*(1-C.RHI)))
    upper = (1+k/limit)*ehi
    print(n, 'lower, upper in millionths', int(lower*10**6), 1+int(upper*10**6))
    assert lower > upper


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    H.cos_bounds = lru_cache(120000)(H.cos_bounds.__wrapped__)
    for args in DATA:
        run(*args)
