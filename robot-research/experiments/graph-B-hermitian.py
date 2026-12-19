#!/usr/bin/env python3
"""Bsign.py -- elementary proof that B has no Hermitian embedding, and its numerical cross-check.
With the parametrisation of hermalg.build (base v1,v9,v19 = e1,e2,e3; v14 = (1,0,x0), v4 = (1,x1,0); all
other vectors Hermitian cross products) the edge 15-17 gives <v15,v17> = -(polynomial in t = |x0|^2,
s = |x1|^2 with positive coefficients and constant term 1), which cannot vanish."""
import random, cmath, sympy
import numpy as np
import hermalg as H
g = 'S???C@_SCOC_A_EAAa@E?gF?EGpPDAQ__'; n, E = H.g6dec(g)
S = H.build(n, E, (1, 9, 19))
f = H.dot(S.ub[15], S.u[17])
print('<v15,v17> =', H.sp(f))
assert all(m[0] == m[H.NP] and m[1] == m[H.NP + 1] for m in f)     # function of t = x0*y0, s = x1*y1 only
print('as polynomial in t=x0*y0, s=x1*y1:', ' '.join('%+d*t^%d*s^%d' % (c, m[0], m[1]) for m, c in sorted(f.items())))
print('all coefficients negative:', all(c < 0 for c in f.values()), ' constant term:', f.get((0,) * (2 * H.NP)))
# vertices used to construct v15 and v17
acc = set()
def anc(v):
    if v in acc: return
    acc.add(v)
    if S.how[v][0] != 'base':
        for p in S.how[v][1:]: anc(p)
anc(15); anc(17)
sub = sorted(acc); print('vertices involved:', sub, ' edges among them:', [(a, b) for a, b in E if a in acc and b in acc])
# numerical cross-check, independent of the polynomial arithmetic: build the chain with numpy
def herm(a, b): return np.vdot(a, b)
random.seed(1); worst = 0; mx = -1e9
for trial in range(2000):
    x0 = complex(random.gauss(0, 1), random.gauss(0, 1)); x1 = complex(random.gauss(0, 1), random.gauss(0, 1))
    v = {1: np.array([1, 0, 0], complex), 9: np.array([0, 1, 0], complex), 19: np.array([0, 0, 1], complex),
         14: np.array([1, 0, x0]), 4: np.array([1, x1, 0])}
    def hc(a, b): return np.conj(np.cross(v[a], v[b]))
    v[3] = hc(9, 14); v[13] = hc(3, 4); v[10] = hc(4, 13); v[16] = hc(9, 10); v[0] = hc(10, 16)
    v[7] = hc(19, 0); v[15] = hc(19, 7); v[17] = hc(14, 10)
    for a in v: v[a] = v[a] / np.linalg.norm(v[a])
    for a, b in E:
        if a in v and b in v and (a, b) != (15, 17): worst = max(worst, abs(herm(v[a], v[b])))
    mx = max(mx, -abs(herm(v[15], v[17])))
print('numpy chain, 2000 random (x0,x1): max |<u,v>| over the other edges of the 12 vertices = %.2e;' % worst,
      'min over samples of normalised |<v15,v17>| = %.4f' % -mx)
