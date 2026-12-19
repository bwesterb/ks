"""Rays with a single outside neighbour.  Modified rule: one ray a (in one base A) is offered by A whenever it is the
largest ray of A; everything else as before.  The only events that change: Z_A now has probability 2Z/3 (it needs the
largest ray of A to be a mate of a), and the outside pair a _|_ c has probability at most
   Q1* = sup_{alpha} P(a largest in A(alpha), x_c > t1)  +  sup_{beta} P(x_a > 1/3, T_C(beta))      (T_C: tongue of c)
(the event is contained in {a largest in A} and ({x_c > t1} or T_C), and a largest implies x_a > 1/3).
Both terms are suprema of one-dimensional integrals; upper bounds by monotone enclosures as in rule.py (padded float64).
 term 1, coordinates of a (s = x_a = u1^2, angle phi from c):  (1/pi) int du1 len{ |phi| < p0(s), dist(phi - alpha, (pi/2)Z) > d1(s) },
         s in (1/3, 1 - t1); for s >= 1/2 the second condition is void.
 term 2, coordinates of c (r = x_c, angle psi from a):         (1/pi) int du2 len{ |psi| < w(r), dist(psi - beta, (pi/2)Z) in (d1(r), d2(r)) },
         cos^2 w(r) = (1/3)/(1 - r),  r in ((1-t3)/2, t1]."""
import numpy as np, math, sys
from rule import *
t1, t3 = 0.483, 0.128; M = 1440
e = np.linspace(0, H, M + 1); lo_, hi_ = e[:-1][:, None], e[1:][:, None]
# term 1
N = 6000; lo, hi = grid(math.sqrt(1 / 3) - PAD, math.sqrt(1 - t1) + PAD, N); slo, shi = np.maximum(lo * lo, 1 / 3), hi * hi
w = p0(np.minimum(slo, 1 - t1), t1) + PAD                        # window half-width, decreasing in s
D1 = np.where(shi < 0.5, d1(np.minimum(shi, 0.5)) - PAD, -PAD)   # lower bound of d1 on the subinterval (0 beyond s = 1/2)
D1 = np.maximum(D1, -PAD); L = 0
for k in (-2, -1, 0, 1, 2):                                      # "largest" arcs: alpha + k pi/2 + (d1, pi/2 - d1)
    L = L + np.minimum(H - 2 * D1, ov(-w, w, lo_ + k * H + D1, hi_ + k * H + H - D1))
L = np.minimum(L, 2 * w); term1 = (L * (hi - lo)).sum(1) / math.pi * (1 + 1e-12)
# term 2: as G_ub with the window x_a > 1/3
N = 4000; lo, hi = grid(math.sqrt((1 - t3) / 2) - PAD, math.sqrt(t1) + PAD, N); slo, shi = lo * lo, np.minimum(hi * hi, 0.4999)
w = np.arccos(np.minimum(1.0, np.sqrt((1 / 3) / (1 - slo)))) + PAD; D1 = d1(shi) - PAD; D2 = d2(shi, t3) + PAD; L = 0
for k in (-2, -1, 0, 1, 2):
    L = L + np.minimum(D2 - D1, ov(-w, w, lo_ + k * H + D1, hi_ + k * H + D2)) + np.minimum(D2 - D1, ov(-w, w, lo_ + k * H - D2, hi_ + k * H - D1))
L = np.where(D2 > D1, np.minimum(L, 2 * w), 0.0); term2 = (L * (hi - lo)).sum(1) / math.pi * (1 + 1e-12)
Q1 = term1.max() + term2.max()
print(f"term 1 <= {term1.max():.6f} (interval at {e[term1.argmax()]*180/math.pi:.2f} deg), term 2 <= {term2.max():.6f} (at {e[term2.argmax()]*180/math.pi:.2f} deg);  Q1* <= {Q1:.6f}")
Z, Q = 0.077621112, 0.005263520
for E in (43, 44, 45):
    print(f"E' = {E}, some ray with one outside neighbour: 10 Z - Z/3 + (E'-1) Q* + Q1* <= {10*Z - Z/3 + (E-1)*Q + Q1:.5f}")
print(f"a ray with no outside neighbour, E' = 45: 10 Z - Z/3 + 45 Q* <= {10*Z - Z/3 + 45*Q:.5f}")
