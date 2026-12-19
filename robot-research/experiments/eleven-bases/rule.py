"""Constants of the two-parameter rule as explicit integrals; upper bounds by monotone enclosures.
All functions return UPPER bounds (padded float64; see cert_iv.py for the interval-arithmetic versions of the 1D constants).
Coordinates: a ray v = e1, s = u1^2, u = (u1, rho cos(phi), rho sin(phi)); measure du1 dphi / (4 pi).
  d1(s) = acos sqrt(s/(1-s))   : v is the largest in a base with mates at angle a  iff dist(phi - a, (pi/2)Z) > d1(s)   (1/3 <= s < 1/2)
  d2(s) = asin sqrt(t3/(1-s))  : smallest of the base < t3                        iff dist(phi - a, (pi/2)Z) < d2(s)
  p0(s) = acos sqrt(t1/(1-s))  : (1-s) cos^2(phi) > t1                            iff dist(phi, pi Z) < p0(s)
"""
import numpy as np, math
PAD = 1e-12
H = math.pi / 2
def d1(s): return np.arccos(np.minimum(1.0, np.sqrt(s / (1 - s))))
def d2(s, t3): return np.arcsin(np.minimum(1.0, np.sqrt(t3 / (1 - s))))
def p0(s, t1): return np.arccos(np.minimum(1.0, np.sqrt(t1 / (1 - s))))
def ov(a0, a1, b0, b1):          # length of [a0,a1] ∩ [b0,b1]
    return np.maximum(0.0, np.minimum(a1, b1) - np.maximum(a0, b0))
def grid(lo, hi, N):
    g = np.linspace(lo, hi, N + 1); return g[:-1], g[1:]

def Z_ub(t1, t3, N=200000):
    """P(base offers nothing) = (6/pi) int_{1/sqrt3}^{sqrt t1} (pi/2 - 2 max(d1,d2)) du1."""
    lo, hi = grid(math.sqrt(1 / 3) - PAD, math.sqrt(t1) + PAD, N); slo, shi = np.maximum(lo * lo, 1/3), np.minimum(hi * hi, 0.5)
    L = np.maximum(0.0, H - 2 * np.maximum(d1(shi), d2(slo, t3)) + 4 * PAD)
    return float((6 / math.pi) * np.sum(L * (hi - lo)) * (1 + 1e-12))
def q_ub(t1, N=200000):
    """P(x_a > t1, x_c > t1) = (2/pi) int_{sqrt t1}^{sqrt(1-t1)} acos sqrt(t1/(1-s)) du1."""
    lo, hi = grid(math.sqrt(t1) - PAD, math.sqrt(1 - t1) + PAD, N)
    return float((2 / math.pi) * np.sum((p0(lo * lo, t1) + PAD) * (hi - lo)) * (1 + 1e-12))
def P_val(t1, t3, N=200000):
    """plateau value: (1/pi) int (d2 - d1) du1 over s in ((1-t3)/2, t1]  (midpoint rule, not a bound)"""
    g = np.linspace(math.sqrt((1 - t3) / 2), math.sqrt(t1), N + 1); m = (g[:-1] + g[1:]) / 2
    return float(np.sum(np.maximum(0, d2(m * m, t3) - d1(m * m))) * (g[1] - g[0]) / math.pi)

def G_ub(t1, t3, al0, al1, N=4000):
    """sup over alpha in [al0,al1] of P(T_A(alpha) and x_c > t1); al0, al1 arrays."""
    al0 = np.atleast_1d(np.asarray(al0, float))[:, None]; al1 = np.atleast_1d(np.asarray(al1, float))[:, None]
    lo, hi = grid(math.sqrt((1 - t3) / 2) - PAD, math.sqrt(t1) + PAD, N); slo, shi = lo * lo, np.minimum(hi * hi, 0.4999)
    w = p0(slo, t1) + PAD; D1 = d1(shi) - PAD; D2 = d2(shi, t3) + PAD
    ok = D2 > D1; L = 0
    for k in (-2, -1, 0, 1, 2):
        L = L + np.minimum(D2 - D1, ov(-w, w, al0 + k * H + D1, al1 + k * H + D2)) + np.minimum(D2 - D1, ov(-w, w, al0 + k * H - D2, al1 + k * H - D1))
    L = np.where(ok, np.minimum(L, 2 * w), 0.0)
    return (L * (hi - lo)).sum(1) / math.pi * (1 + 1e-12)

def sig_ub(t1, t3, g0, g1, N=4000):
    """sup over gamma in [g0,g1] of P(v offered in b, v not the largest in b'), b' = b turned by gamma about v."""
    g0 = np.atleast_1d(np.asarray(g0, float))[:, None]; g1 = np.atleast_1d(np.asarray(g1, float))[:, None]
    tot = 0
    for (a, b, tongue) in ((math.sqrt((1 - t3) / 2) - PAD, math.sqrt(t1), True), (math.sqrt(t1), math.sqrt(0.5) , False)):
        lo, hi = grid(a, b, N); slo, shi = np.maximum(lo * lo, 1/3), np.minimum(hi * hi, 0.5)
        D1 = d1(shi) - PAD; DU = (d2(shi, t3) + PAD) if tongue else np.full_like(D1, H / 2 + PAD); E1 = d1(slo) + PAD
        L = 0
        for k in (-2, -1, 0, 1, 2):
            Lk = 0
            for (x0, x1) in ((D1, DU), (H - DU, H - D1)):
                Lk = Lk + ov(x0, x1, g0 + k * H - E1, g1 + k * H + E1)
            L = L + np.minimum(Lk, 2 * E1)
        L = np.where(DU > D1, np.minimum(L, 2 * (DU - D1)), 0.0)
        tot = tot + (L * (hi - lo)).sum(1)
    return tot * 2 / math.pi * (1 + 1e-12)

def _hit(xl, xh, D1, D2):
    r = np.zeros(xl.shape, bool)
    for k in (-2, -1, 0, 1):
        r |= (xl < k * H + D2) & (xh > k * H + D1); r |= (xl < k * H - D1) & (xh > k * H - D2)
    return r
def J4_ub(t1, t3, al0, al1, be0, be1, n=64, cells=None):
    """sup over the box of P(T_A(alpha) and T_C(beta)).  cells: optional (a0,a1,b0,b1) arrays; returns (bound, undecided cells)"""
    if cells is None:
        lo, hi = grid(math.sqrt((1 - t3) / 2) - PAD, math.sqrt(t1) + PAD, n)
        a0, b0 = [x.ravel() for x in np.meshgrid(lo, lo, indexing="ij")]; a1, b1 = [x.ravel() for x in np.meshgrid(hi, hi, indexing="ij")]
    else: a0, a1, b0, b1 = cells
    wl = 1 - a1 * a1 - b1 * b1; wh = 1 - a0 * a0 - b0 * b0
    assert wl.min() > 0.03
    wgt = (a1 - a0) * (b1 - b0) / np.sqrt(wl)
    thA0 = np.arctan(np.sqrt(wl) / b1) - PAD; thA1 = np.arctan(np.sqrt(wh) / b0) + PAD
    thC0 = np.arctan(np.sqrt(wl) / a1) - PAD; thC1 = np.arctan(np.sqrt(wh) / a0) + PAD
    sA = np.minimum(a1 * a1, 0.4999); sC = np.minimum(b1 * b1, 0.4999)
    A1, A2 = d1(sA) - PAD, d2(sA, t3) + PAD; C1, C2 = d1(sC) - PAD, d2(sC, t3) + PAD
    tot = 0.0
    for e in (1, -1):
        xa = (thA0 - al1, thA1 - al0) if e == 1 else (-thA1 - al1, -thA0 - al0)
        ha = _hit(xa[0], xa[1], A1, A2) & (A2 > A1)
        if not ha.any(): continue
        for s in (1, -1):
            xc = (thC0 - be1, thC1 - be0) if s == 1 else (-thC1 - be1, -thC0 - be0)
            hc = _hit(xc[0], xc[1], C1, C2) & (C2 > C1)
            tot += float(wgt[ha & hc].sum())
    return tot / (2 * math.pi) * (1 + 1e-12)
if __name__ == "__main__":
    t1, t3 = 0.48, 0.12; d = math.pi / 180
    print("Z", Z_ub(t1, t3), "q", q_ub(t1), "P", P_val(t1, t3), "z-12P", None)
    for a in (5, 13, 20, 40, 45): print("G", a, G_ub(t1, t3, a * d, a * d)[0])
    for g in (10, 30, 45): print("sig", g, sig_ub(t1, t3, g * d, g * d)[0])
    for (a, b) in ((45, 45), (5, 5), (0, 5), (45, 40), (20, 20)):
        print("J4", a, b, [round(J4_ub(t1, t3, a * d, a * d, b * d, b * d, n) * 1e6, 1) for n in (64, 256, 1024)])
