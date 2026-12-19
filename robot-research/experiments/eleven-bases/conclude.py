"""Integer conclusions from the certified constants of the rule (t1, t3) = (483/1000, 16/125).
Inequality:  T Z + E' Q* + N_sh sigma* >= 1,   N_sh = sum_v k_v (k_v - 1) = number of ordered pairs of bases sharing a ray.
  Z      <= 0.077621112   cert_iv.py (mpmath interval arithmetic, 100000 subintervals)
  q(t1)  <= 0.002679507   cert_iv.py (the closed form gives 0.0026794871)
  F*     <= 0.002584013   certF.py 0.483 0.128 1440 256 (1440 x 1440 boxes of 1/16 degree, 256 x 256 cells; padded float64)
  sigma* <= 0.005240779   certF.py (5760 intervals of 1/64 degree; padded float64)
  Q*     =  q(t1) + F*  <= 0.005263520"""
from fractions import Fraction as Fr
Z, q, F, sg = Fr("0.077621112"), Fr("0.002679507"), Fr("0.002584013"), Fr("0.005240779"); Q = q + F
print(f"Q* <= {float(Q):.9f};  (1 - 10 Z)/Q* = {float((1-10*Z)/Q):.4f}")
for name, nsh, emax in (("n = 30, ten disjoint bases", 0, 45), ("n = 29, one ray in two bases", 2, 44), ("n = 28, two rays in two bases (both open structures)", 4, 43)):
    e = 0
    while 10 * Z + nsh * sg + e * Q < 1: e += 1
    lhs = 10 * Z + nsh * sg + (e - 1) * Q
    print(f"{name}: with E' = {e-1} the left side is at most {float(lhs):.6f} < 1, so E' >= {e} (maximum {emax}); E' + S2 >= {e + nsh};  at E' = {emax}: {float(10*Z + nsh*sg + emax*Q):.4f}")
    for slackname, f in (("Z", 10), ("Q*", e - 1)): print(f"     tolerance: {slackname} could be larger by {float((1 - lhs)/f):.2e}")
