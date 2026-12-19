"""Upper bound on  F* = sup_{alpha,beta} [ G(alpha) + G(beta) + J4(alpha,beta) ]  and on sigma* = sup_gamma sigma'(gamma).
Every box of a grid of M x M boxes of (alpha,beta) in [0,90]^2 gets an upper bound valid for the whole box."""
import numpy as np, math, sys, time
from rule import *
t1, t3 = float(sys.argv[1]), float(sys.argv[2]); M = int(sys.argv[3]); n = int(sys.argv[4]); tag = sys.argv[5]
t0 = time.time(); e = np.linspace(0, H, M + 1); lo_, hi_ = e[:-1], e[1:]
Gf = G_ub(t1, t3, lo_, hi_, 4000)
lo, hi = grid(math.sqrt((1 - t3) / 2) - PAD, math.sqrt(t1) + PAD, n)
a0, b0 = [x.ravel() for x in np.meshgrid(lo, lo, indexing="ij")]; a1, b1 = [x.ravel() for x in np.meshgrid(hi, hi, indexing="ij")]
wl = 1 - a1 * a1 - b1 * b1; wh = 1 - a0 * a0 - b0 * b0; assert wl.min() > 0.03
wgt = (a1 - a0) * (b1 - b0) / np.sqrt(wl)
thA0 = np.arctan(np.sqrt(wl) / b1) - PAD; thA1 = np.arctan(np.sqrt(wh) / b0) + PAD
thC0 = np.arctan(np.sqrt(wl) / a1) - PAD; thC1 = np.arctan(np.sqrt(wh) / a0) + PAD
sA = np.minimum(a1 * a1, 0.4999); sC = np.minimum(b1 * b1, 0.4999)
A1, A2 = d1(sA) - PAD, d2(sA, t3) + PAD; C1, C2 = d1(sC) - PAD, d2(sC, t3) + PAD
act = (A2 > A1) & (C2 > C1)
def hits(th0, th1, D1, D2, sign):
    Hm = np.zeros((M, int(act.sum())), np.float64)
    for i in range(M):
        x = (th0 - hi_[i], th1 - lo_[i]) if sign == 1 else (-th1 - hi_[i], -th0 - lo_[i])
        Hm[i] = _hit(x[0][act], x[1][act], D1[act], D2[act])
    return Hm
from rule import _hit
J4 = np.zeros((M, M))
HC = [hits(thC0, thC1, C1, C2, s) for s in (1, -1)]
for eps in (1, -1):
    HA = hits(thA0, thA1, A1, A2, eps) * wgt[act][None, :]
    for s in (0, 1): J4 += HA @ HC[s].T
    del HA
J4 *= (1 + 1e-9) / (2 * math.pi)
F = Gf[:, None] + Gf[None, :] + J4
i, j = np.unravel_index(F.argmax(), F.shape)
print(f"t1={t1} t3={t3} M={M} n={n}: max G box bound {Gf.max():.9f}; max J4 box bound {J4.max():.9f}; max F box bound {F.max():.9f} at box ({lo_[i]*180/math.pi:.3f},{lo_[j]*180/math.pi:.3f}) deg; asym {np.abs(F-F.T).max():.2e}; {time.time()-t0:.0f}s", flush=True)
np.savez_compressed(f"F_{tag}.npz", F=F.astype(np.float32), Gf=Gf, J4max=J4.max())
g = np.linspace(0, H, 5760 + 1); sg = sig_ub(t1, t3, g[:-1], g[1:], 8000)
print(f"sigma* <= {sg.max():.9f} (interval starting at {g[sg.argmax()]*180/math.pi:.3f} deg)")
