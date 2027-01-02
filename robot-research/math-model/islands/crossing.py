"""Rational checks for 039i, seventeen bases. Run with Python 3 and assertions."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

import harmonic_overlap as H

# The only irrational in the zonal coefficients is c=1/sqrt(2).
# Multiplication by sqrt(2) makes the simplex checks rational.
K = (62398723, 20320003, -60711140, 3288244, -69930899, 22584510,
     -9241388, 22423649, 17123185, 2523444, 5181839, -5409872, -10550299)
AREA = Q(419, 10000)
DIM = (4, 6, 8, 10, 14, 18, 22, 26, 30)
U, V, *A = [Q(t, 10**10) for t in (
    15623946, 522035796, 7146795, 44264695, 780898, 17502470,
    9671413, 5641657, 3020988, 1286724, 373975)]
RLO = Q(H.RT2, 2*H.S)
RHI = Q(H.RT2+1, 2*H.S)
ELO = 17*(3*RLO-2)-2
EHI = 17*(3*RHI-2)-2


def maximum():
    """The maximum is at most eleven if the one-failure area is small."""
    degrees = H.L
    H.L = tuple(range(0, 25, 2))
    w = [Q(t, 10**8) for t in K]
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
    f, h = 18360, -20620
    a = H.triangle(lo[::-1], lo[::-1], lo[::-1], den, f)
    b = H.triangle(hi, lo, lo, den, h)
    assert (12*f+5*h)*RLO/10**6 > w[0]*EHI + Q(1002, 1000)*AREA
    print('maximum', p, a, b)


# Bounds for the pair kernel. All nonnegative real variables on the
# one-dimensional subdivision below are stored in units of 1/S.
S = 10**16
N = 128
LAMBDA = 204*S//10000
TAU = S//50
EPS = S//5000
PRIVATE = 370*S//10**6


def ceildiv(x, y):
    assert x >= 0 and y > 0
    return (x+y-1)//y


def sqrtlo(x):
    return isqrt(max(0, x)*S)


def layers():
    def bounds(j):
        # F(r) = sqrt(1-r^2) - r arccos(r), r = j/N
        a, b = H.acos_bounds(j*j, N*N)
        v = isqrt(S*S*(N*N-j*j))
        return (Q(v, S*N)-Q(j*b, N*H.M)*Q(31416, 10000),
                Q(v+1, S*N)-Q(j*a, N*H.M)*Q(314159, 100000))
    z = [bounds(j) for j in range(N+1)]
    for j in range(1, N+1):
        q = z[j-1][1]-z[j][0]
        yield (ceildiv(q.numerator*S, q.denominator),
               ceildiv(j*LAMBDA, N), EPS+ceildiv(j*TAU, N))


@lru_cache(None)
def steps():
    return tuple(layers())


def crossing(i, m):
    """Return upper bounds for the combined and opposite crossing kernels."""
    a, b = i*S//m, ceildiv((i+1)*S, m)
    u, v = isqrt(S*S-b*b), isqrt(S*S-a*a)+1
    g, G = max(0, a+u-S), b+v-S
    B = S-b+u
    gneg = v-S-a
    negden = sqrtlo(S+a+u-LAMBDA)
    outden = sqrtlo(B-LAMBDA)
    inden = sqrtlo(B)
    rg = sqrtlo(g)

    def inside(t):
        # sqrt(x)-sqrt((x-t)_+) is largest at x=t.
        x = max(g, min(t, G))
        return (min(786*S//1000, ceildiv(
            (sqrtlo(x)+1-sqrtlo(x-t))*S, inden)) if inden else 786*S//1000)

    neg = out = inn = 0
    for weight, dx, dy in steps():
        neg += weight*(sqrtlo(gneg+dx)+1)
        out += weight*(sqrtlo(g+dx)+1-rg)
        inn += weight*inside(dy)
    neg = ceildiv(neg, negden)
    out = min(1571*S//1000, ceildiv(out, outden)) if outden else 1571*S//1000
    out = ceildiv((S-a)*out, S)
    inn = ceildiv(inn, S)
    lo = neg+out+ceildiv(11*inside(EPS), 1000)
    # 2 tau/(sqrt(2) pi^2) < 0.002866.
    comb = ceildiv(2866*(lo+inn), 10**6)
    opp = ceildiv(2866*(lo+ceildiv(inn*min(1000*S, 1023*(S-a)), 1000*S)), 10**6)
    return comb, opp


def certify_crossing(z, den, i=0, m=1):
    """Use the preceding secant as a lower bound, as in H.certify_lens."""
    n = len(z)-1
    y = H.lens(i, m)[0] if i else 0
    slope = y-H.lens(i-1, m)[1] if i else 0
    cost, opp = crossing(i, m)
    if opp <= PRIVATE and all(
            9*(x*S+cost*den)*H.S*H.M*n <= 2*(y*n+j*slope)*den*S
            for j, x in enumerate(z)):
        return 1
    assert m < 2**30, (i, m, cost, opp)
    p, q = H.split(z)
    return (certify_crossing(p, den << n, 2*i, 2*m)
            + certify_crossing(q, den << n, 2*i+1, 2*m))


def final():
    assert 0 < ELO <= EHI
    assert min(H.A) > 0
    assert 1-RHI > H.U+H.V+sum(H.A)
    print('lens', H.certify_lens(*H.bernstein(H.A, False, H.U, H.V)))
    rho = 1-RHI
    twice = (51*(1-RLO))**2
    D = 101
    var = (2601-D)*H.U+(867-D)*H.V-D*sum(H.A)+D*rho-twice
    assert var+ELO*(1+ELO) > 10*(AREA+EHI)
    h = Q(45, 10000)
    assert Q(999800061, 10**9)**2 > Q(2500, 2501)
    assert rho-Q(H.lens(999800061, 10**9)[1], H.S*H.M) > h
    assert 2*Q(1, 50)/(2*RLO*Q(314159, 100000)**2) < Q(2866, 10**6)
    assert min(A) > 0
    degrees = H.L
    H.L = DIM
    poly = H.bernstein(A, False, U, V)
    H.L = degrees
    print('pair bins', certify_crossing(*poly))
    for j in range(4):
        D = 93+2*j
        score = (2601-D)*U+(867-D)*V-D*sum(A)
        gain = ((51-j)*h+score/2-(9+j)*(8+j)*Q(PRIVATE, 2*S)
                -(twice-D*rho-ELO*(1+ELO))/9)
        assert gain > (4*EHI+7*AREA)/3
        print(D, 'lower, upper in millionths', int(gain*10**6),
              1+int((4*EHI+7*AREA)*10**6/3))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    maximum()
    final()
