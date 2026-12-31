"""Exact check for 085. Python 3.10 or later, assertions enabled."""
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "islands"))
import harmonic_overlap as oh


# Integers in units of 10^(-11), except the degree in each row.
# A final zero degree means all remaining positive even degrees.
SCALE = 10**11
BENDS = ((99852352200, 2849951654), (99778824800, 2504167276), (99469571400, 272857273), (99336981500, 6020016729))
T = -33168174084
F0 = -4917322530
J = 1661336398
CHI = 207508758080
A2 = 251491081
A0 = 140739828
ROWS = (
    (2, 16533187187, -33066374375, 16533186187),
    (4, 21915303946, -13509562685, 19456321217),
    (6, -3650939561, 7301879121, -3650940561),
    (8, 7068545399, 12268804497, 4581045966),
    (10, -11460313289, 24955359777, -19307882742),
    (12, 7922537991, 30808536711, -229210996),
    (14, -12070382192, 20634518113, -13189679550),
    (16, 10886667123, 40400486958, -3948650122),
    (18, -1999772354, 10267127738, -2796634665),
    (20, -2238232877, 37496979601, -8156463943),
    (22, 4297204664, 3726191759, 1882147081),
    (24, -6574010570, 21976529328, -7125793332),
    (26, 6244913464, -317378183, 3646855222),
    (28, -4053563154, 7406893679, -4060456623),
    (30, 1031411780, 1721470343, 511134522),
    (32, 922706355, -779337394, 913592369),
    (34, -1172183923, 3912074251, -1310972608),
    (36, 1732844677, 889486639, 1593589519),
    (38, -1831177209, 5646168783, -2032659355),
    (40, 682733151, 4194360812, 447792190),
    (0, 0, 5249286422, -862892871),
)

def unpack(n):
    return Q(n, SCALE)


t, f0, J0, chi, a2, a0 = map(unpack, (T, F0, J, CHI, A2, A0))
rows = {l: tuple(map(unpack, z)) for l, *z in ROWS}
bends = [(unpack(x), unpack(w)) for x, w in BENDS]
degrees = tuple(sorted(set(rows) - {0}))
assert degrees == tuple(range(2, max(degrees)+1, 2))
_, u, r = rows[0]
f1 = f0 + J0 - r


def polynomials(x, n):
    z = [Q(1), x]
    for j in range(1, n):
        z.append(((2*j+1)*x*z[j]-j*z[j-1])/(j+1))
    return z


def spectral():
    # Bound all P_l(x), l >= n, by the square root of D_n(x) from 039g.
    n = 240
    assert all(0 < x < 1 and w > 0 for x, w in bends)
    sites = {Q(0), *(x for x, w in bends), *(2*x*x-1 for x, w in bends)}
    p = {x: polynomials(x, n+1) for x in sites}
    def weight(l):
        return p[0][l] + sum(w*(2*p[x][l]-p[2*x*x-1][l]-1) for x,w in bends)
    def test(value, row):
        h, U, R = row
        a, b = value-t+h, h-R
        assert a >= 0 and b >= 0 and 4*a*b >= (2*h+U)**2
    assert weight(0) == 1 and rows[0][0] == 0 and max(degrees) < n
    for l in range(2, n, 2):
        test(weight(l), rows.get(l, rows[0]))
    bound = {}
    for x in sites:
        value = p[x][n]**2 + (p[x][n+1]-x*p[x][n])**2/(1-x*x)
        bound[x] = Q(isqrt(int(10**12*value))+1, 10**6)
    tail = -bound[0]-sum(w*(2*bound[x]+bound[2*x*x-1]+1) for x,w in bends)
    test(tail, rows[0])


def legendre(l, j):
    # Coefficient of x^(l-2j).
    return Q((-1)**j*comb(l, j)*comb(2*l-2*j, l), 2**l)


def at_cut(l):
    # P_l(1/sqrt(2)) * sqrt(2), odd l.
    assert l % 2 == 1
    return sum(legendre(l, j)/2**(l//2-j) for j in range(l//2+1))


def controls(w, squared=True):
    # Bernstein coefficients on [0,1] of sum w[l] P_l(x),
    # in the variable x^2 for squared=True.
    step = 2 if squared else 1
    b = [Q(0)]*(max(w)//step+1)
    for l, v in w.items():
        assert not l % 2
        for j in range(l//2+1):
            b[(l-2*j)//step] += v*legendre(l,j)
    return oh.controls(b)


def round_up(x):
    # triangle() expects a lower bound in millionths.
    assert x < 0
    return int(x*Q(oh.RT2, oh.S)*10**6)


def kernels():
    W, L, K = {}, {}, {}
    for l in degrees:
        h, U, R = rows[l]
        W[l] = h*(2*l+1)
        if l == 2:
            continue
        diff = at_cut(l-1)-at_cut(l+1)
        L[l] = (U-u)*diff
        K[l] = (U+R-u-r)*diff**2/(2*(2*l+1))
    cells = oh.certify_positive(controls({0: chi, **{l: -v for l,v in W.items()}})[0])
    z, den = controls(L)
    a, b = oh.split(z)
    den <<= len(z)-1
    fail = oh.triangle(a[::-1], a[::-1], a[::-1], den, round_up(f1))
    hit = oh.triangle(b, a, a, den, round_up(f0))
    assert J0 > 0
    lens = {0: a0/J0, 2: a2/J0, **{l: -v/J0 for l,v in K.items()}}
    count = oh.certify_lens(*controls(lens, False))
    print("Subdivisions for excess pairs, missed, hit and lens", cells, fail, hit, count)
    return sum(K.values())


def finish(K1):
    rho_lo = 1-Q(oh.RT2+1, 2*oh.S)
    rho_hi = 1-Q(oh.RT2, 2*oh.S)
    d_lo = 11-36*rho_hi
    d_hi = 11-36*rho_lo
    b = 1-d_hi
    assert Q(544,1000) < b and 0 < d_lo < d_hi < 1
    assert u > 0 and chi > 0 and f1 > f0 and f1+11*f0 < 0
    a1 = J0*rho_lo+K1-a2
    assert a1-a0 > Q(17,10000)

    def value(a):
        return (a*a-a/2+t*a*(1-a)+u*d_lo*a-chi*(a-b)**2
                -(f1-f0)*d_hi*(1-d_lo)+(f1+11*f0)*(a-b)
                +(36**2-44)*a0+44*a1-J0*(36*rho_hi)**2)

    cut = Q(645,1000)
    assert 1-t-chi < 0
    base = min(value(Q(544,1000)), value(cut))
    print("Constant and gain per diagonal entry in millionths", int(10**6*base), int(10**6*(a1-a0)))
    assert base > Q(1048,10**6) and a1-a0 > Q(1718,10**6)

    # Above cut, use the elementary degree-two estimate.
    g = Q(5,16)
    h = 5*(Q(1,2)-g)
    assert 1+g-h > 0 and 2*cut*(1+g)-g-Q(1,2)-2*h*(cut-b) > 0
    assert cut*cut-cut/2-g*cut*(1-cut)-h*(cut-b)**2 > Q(12,1000)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    spectral()
    finish(kernels())
