"""Logic check of the rule (t1,t3) and of the three failure events on Peres-33, Conway-Kochen-31 and random sub-configurations
(mostly colourable).  Events:  Z_b: base b offers nothing;  X_ac: outside pair with both rays coloured 1;
S_{v,b,b'}: v offered by b and v not the largest ray of another base b' through v.
Whenever no event occurs the colouring must be a valid 010-colouring.  Each event probability must be below its constant."""
import numpy as np, math, sys
sys.path.insert(0, '/home/claude/ks-results/agents/ineq2')
from common import systems, structure, sphere
t1, t3 = 0.483, 0.128; Zc, supQ, sig = 0.077621112, 0.005263520, 0.005240779
rng = np.random.default_rng(7); N = 400_000; nofail = 0; mxp = mxs = mxz = 0; ncfg = 0; full = {}
for name, V0 in systems().items():
    for trial in range(13):
        U = sphere(N, 100 + trial)
        V = V0 if trial == 0 else V0[rng.permutation(len(V0))[: rng.integers(12, len(V0) - 2)]]
        E, B, X, k = structure(V); n = len(V)
        if not B: continue
        ncfg += 1; Bm = np.array(B); Em = np.array(E); kk = np.array(k)
        x = (U @ V.T) ** 2; s = np.sort(x[:, Bm], axis=2); ok = (s[:, :, 2] > t1) | (s[:, :, 0] < t3)
        col = np.ones((N, n), bool); col[:, kk == 0] = False; off = {}; lar = {}
        for bi, b in enumerate(B):
            for v in b:
                lar[(v, bi)] = x[:, v] >= s[:, bi, 2]; off[(v, bi)] = ok[:, bi] & lar[(v, bi)]; col[:, v] &= off[(v, bi)]
        Zev = ~ok; mxz = max(mxz, Zev.mean(0).max()); ev = Zev.any(1); tot = Zev.mean(0).sum()
        for a, c in X: pr = col[:, a] & col[:, c]; ev |= pr; mxp = max(mxp, pr.mean()); tot += pr.mean()
        for (v, bi) in off:
            for (v2, bj) in off:
                if v2 == v and bj != bi: pr = off[(v, bi)] & ~lar[(v, bj)]; ev |= pr; mxs = max(mxs, pr.mean()); tot += pr.mean()
        valid = (col[:, Bm].sum(2) == 1).all(1) & ~(col[:, Em[:, 0]] & col[:, Em[:, 1]]).any(1)
        bad = (~ev & ~valid).sum(); nofail += (~ev).sum()
        assert bad == 0, (name, trial, bad)
        if trial == 0:
            nsh = sum(kv * (kv - 1) for kv in k); T = len(B)
            print(f"{name}: T={T} E'={len(X)} ordered sharing pairs={nsh}: directions without event {(~ev).sum()} of {N}; sum of event probabilities {tot:.3f}; bound T Z + E' Q* + N s* = {T*Zc + len(X)*supQ + nsh*sig:.3f}")
print(f"{ncfg} configurations: {nofail} directions without an event, all valid colourings.  Largest P(Z_b) {mxz:.5f} (Z {Zc:.5f}); largest outside-pair probability {mxp:.5f} (Q* {supQ:.5f}); largest shared-ray probability {mxs:.5f} (sigma* {sig:.5f}); MC noise about {math.sqrt(supQ/N):.5f}")
