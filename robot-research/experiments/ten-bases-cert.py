#!/usr/bin/env python3
"""A Kochen-Specker system in R^3 has at least 10 bases: statement, proof and certified constants.

Setting.  V a finite set of rays in R^3, not 010-colourable.  Bases = orthogonal triples in V,
T their number.  Rays in no base can be removed (colour them 0), so every ray is in a base.
k_v = number of bases through v.  E' = number of orthogonal pairs not contained in a base.
S = sum of k_v over the rays with k_v >= 2.

Rule (direction u, threshold t in [1/3,1/2)).  x_v = <u,v>^2.  Colour v with 1 iff x_v > t and
x_v > x_w for every w that shares a base with v.  For almost every u this fails to be a
010-colouring only if one of these events occurs:
   Z_b      (b a base)                 all three x <= t                      probability z(t)
   X_{a,c}  (a _|_ c, not in a base)   x_a > t and x_c > t                   probability q(t)
   S_{v,w}  (k_v >= 2, w shares a base with v)   x_w > x_v > t               probability q(t)/2
(No base gets two 1s.  A base without 1 either has its largest x <= t, or its largest ray v is
beaten in another base by some w.  Two orthogonal rays both 1 are not in a common base.)
There are 2 k_v events S_{v,w} for each v with k_v >= 2.  Since every direction fails,

      T z(t) + (E' + S) q(t) >= 1            for all t in [1/3, 1/2).            (*)

Constants.  For w uniform on the sphere, (w1^2, w2^2, w3^2) has w1 uniform on [-1,1]:
   q(t) = P(w1^2 > t, w2^2 > t) = 1 - (4c/pi) acos(c/sqrt(1-c^2)) - (2/pi) atan(c^2/sqrt(1-2c^2)),
   z(t) = P(max <= t) = 1 - 3(1-c) + 3 q(t) = 3c - 2 + 3 q(t),         c = sqrt(t), 1/3 <= t < 1/2.

Counting.  An orthogonal pair {a,c} outside the bases joins two DISJOINT bases (a common ray w
would make {a,c,w} a base), and two disjoint bases are joined by at most one such pair (two
pairs would force two of the six rays to be parallel).  Two bases share at most one ray.  So
   E' <= C(T,2) - sum_v C(k_v,2),     E' + S <= C(T,2) + #{v : k_v = 2} <= C(T,2) + floor(3T/2).

Nine bases.  For T <= 9: E' + S <= 36 + 13 = 49, and 9 z(t0) + 49 q(t0) < 0.974 < 1 at
t0 = 607/1250, contradicting (*).  Hence T >= 10.

For T >= 10, (*) gives E' + S >= K(T) (table printed below): K(10) = 38.55.., so 39.

This script evaluates the closed forms in interval arithmetic (cert.py checks the closed form of
q against rigorous Riemann sums of the defining integral).  validate_rule.py checks the rule and
(*) on the systems of Peres (33 rays) and Conway-Kochen (31 rays).
"""
from fractions import Fraction
from mpmath import iv, mp, mpf
from cert import q_iv

def z_iv(t):
    T = iv.mpf(t.numerator) / iv.mpf(t.denominator)
    return 3 * iv.sqrt(T) - 2 + 3 * q_iv(t)

def lo(x): return mpf(x.a) if not hasattr(x.a, 'a') else mpf(x.a.a)
def hi(x): return mpf(x.b) if not hasattr(x.b, 'b') else mpf(x.b.b)

if __name__ == "__main__":
    t0 = Fraction(607, 1250)
    v = 9 * z_iv(t0) + 49 * q_iv(t0)
    print(f"t0 = {t0}: z in [{mp.nstr(lo(z_iv(t0)), 15)}, {mp.nstr(hi(z_iv(t0)), 15)}], q in [{mp.nstr(lo(q_iv(t0)), 15)}, {mp.nstr(hi(q_iv(t0)), 15)}]")
    print(f"9 z(t0) + 49 q(t0) <= {mp.nstr(hi(v), 15)}  < 1: {hi(v) < 1}")
    assert hi(v) < 1
    print("K(T): E' + S >= K(T)")
    for T in range(9, 21):
        best = None
        for k in range(3340, 4990, 2):
            t = Fraction(k, 10000)
            b = (1 - T * z_iv(t)) / q_iv(t)
            if best is None or lo(b) > best[0]: best = (lo(b), t)
        print(f" T={T}: K >= {mp.nstr(best[0], 10)} at t={best[1]}  -> E'+S >= {int(mp.ceil(best[0]))}")
