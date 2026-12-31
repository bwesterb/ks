"""One-failure area through seventeen bases. See 039b and harmonic_overlap.py."""
from fractions import Fraction as Q
from functools import lru_cache

import harmonic_overlap as H

# f, h in millionths. C for the gradient bound. b in units of 10^-10.
DATA = {
    14: (10467, -13999, 50, (-115056162, -22812318, 39868885, 32364869,
         -11981747, 3404933, -581614, -3718507, 2240869, -623085)),
    15: (12562, -17263, 40, (-139306732, -29502801, 45983284, 37984629,
         -14147638, 4241833, -456847, -4230870, 2591817, -827106)),
    16: (14698, -20799, 30, (-164452075, -37016023, 51619558, 43524104,
         -16230575, 5226806, -183297, -4645346, 2939364, -1019268)),
    17: (16792, -24625, 25, (-189834648, -45635026, 56041138, 48404234,
         -18190220, 6234014, 88784, -4876732, 3397425, -1050533)),
}


@lru_cache(None)
def prepare(t):
    a, b, C, row = DATA[t] if t in DATA else (*H.B[t][:2], {12:92,13:64}[t], H.B[t][2])
    coeff = [Q(v, 10**10) for v in row]
    z, den = H.bernstein(coeff, True)
    y, v = H.split(z)
    den <<= len(z)-1
    H.triangle(y[::-1], y[::-1], y[::-1], den, a)
    H.triangle(v, y, y, den, b)
    p = H.poly([w*w/u for w, u in zip(coeff, H.A, strict=True)], False)
    H.reach(p, C)
    return Q(a, 10**6), Q(b, 10**6), C, p


def lower(t, D):
    f, h, C, p = prepare(t)
    price = sum(p)
    lo = 1 - Q(H.RT2+1, 2*H.S)
    hi = 1 - Q(H.RT2, 2*H.S)
    wlo, whi = t*(1-3*hi)-1, t*(1-3*lo)-1
    assert whi >= wlo > 0
    var = ((9*t*t-D)*H.U + (3*t*t-D)*H.V - D*sum(H.A)
           + D*lo - (3*t*hi)**2)
    diff = var - max(whi*(1-wlo), wlo*(1-wlo))
    x0 = H.tune(t, diff, f, h, price)
    cut = t-2 if t >= 14 else t-3
    high = min((diff + max(Q(0), f*m+h*(t-m))**2/price)/(m-1)
               for m in range(cut+1, t+1))
    saving = H.spread(p, C, x0/(cut-2))
    low = H.tune(t, diff, f, h, price-saving)
    return 1-whi+min(high, low)


if __name__ == '__main__':
    assert min(H.A) > 0
    assert 1-Q(H.RT2+1, 2*H.S) > H.U+H.V+sum(H.A)
    print('lens intervals', H.certify_lens(*H.bernstein(H.A, False, H.U, H.V)))
    for t in range(12, 18):
        print(t, [H.floor_scaled(lower(t, 9*t-2*b)) for b in range(30, 21, -1)])
