At least ten bases
==================

The theorem, the inequality and the bound 39 for ten bases are proved in
Lean 4 with Mathlib in `../lean-ten-bases/`.  For 12, 15, 16 and 17 bases
the Lean proof gives one less than the table below.

Found by a subagent on 18 December 2026; the argument below was checked
by Claude, the constants recomputed in floating point and by Monte Carlo.
Not reviewed otherwise.  The literature was not searched for a bound
above 9 (9 is the covering lemma of Li and Ganesh, arXiv:2611.35799,
appendix D).  Certified constants: `~/ks-results/agents/p6/cert2.py`.

Statement
---------

Let S be a Kochen-Specker system in R^3 with T bases.  Write E' for the
number of orthogonal pairs not contained in a base, k_v for the number of
bases through the ray v, and S2 for the sum of k_v over the rays with
k_v >= 2.  For every t with 1/3 <= t < 1/2,

    T z(t) + (E' + S2) q(t) >= 1,

where, with c = sqrt(t),

    q(t) = 1 - (4c/pi) acos(c / sqrt(1 - c^2)) - (2/pi) atan(c^2 / sqrt(1 - 2c^2)),
    z(t) = 3c - 2 + 3 q(t).

Consequently T >= 10.

Preliminaries
-------------

1. *Every ray may be assumed to lie in a base.*  A ray in no base can be
   coloured 0, so removing it leaves a Kochen-Specker system with the
   same bases.  Hence n <= 3T.
2. *Two bases share at most one ray.*
3. *An orthogonal pair a, c outside the bases joins disjoint bases:* if a
   base through a and a base through c shared a ray w, then {a, c, w}
   would be a base.
4. *Two disjoint bases A, C carry at most one such pair.*  Take A as the
   coordinate axes.  If a1 ⟂ c1 and a2 ⟂ c2 then c1 = (0, x, y) and
   c2 = (p, 0, r) with yr = 0, so c1 = a2 or c2 = a1.  If a1 ⟂ c1 and
   a1 ⟂ c2 then a1 = c3.
5. So E' <= C(T,2) - sum_v C(k_v, 2): pairs of bases, minus those that
   meet.

The rule
--------

Let u be uniform on the sphere and x_v = <u, v>^2.  In a base the three
x_v sum to 1.  Colour v with 1 iff x_v > t and x_v is the largest value
in every base through v.  Ignore ties (probability 0).

No base gets two 1s.  So the colouring is valid unless one of these
happens:

 (a) Some base has no 1.  Let w be its largest ray.  Either x_w <= t, so
     all three values are at most t; or x_w > t and w is not the largest
     in another base through it: some base-mate w' of w has
     x_w' > x_w > t.
 (b) Two orthogonal rays in no common base are both 1, so both exceed t.

Probabilities, for orthogonal rays a, b:

 * P(x_a > t) = 1 - c (a zone of the sphere).
 * q(t) = P(x_a > t and x_b > t), given by the formula above.
 * P(all three of a base <= t) = 1 - 3(1 - c) + 3q = z(t), by
   inclusion-exclusion; three values above t > 1/3 is impossible.
 * P(x_b > x_a > t) = q/2.

Union bound: T z for the bases with all values small; E' q for (b);
and for each ray v with k_v >= 2, which has 2 k_v base-mates, 2 k_v q/2.
A Kochen-Specker system has no valid colouring, so the events cover the
sphere and the sum is at least 1.

Nine bases
----------

By 5, E' + S2 <= C(T,2) + sum over k_v >= 2 of (k_v - C(k_v, 2)), and
k - C(k,2) is 1 for k = 2 and at most 0 beyond.  The rays with k_v = 2
number at most 3T/2.  For T = 9: E' + S2 <= 36 + 13 = 49.  At
t = 607/1250: q = 0.0020866, z = 0.0968100, and

    9 z + 49 q = 0.97354 < 1.

Fewer bases only make it smaller.  So T >= 10.

Lower bounds on E' + S2
-----------------------

| T | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|----|----|----|----|----|----|----|----|
| E' + S2 at least | 39 | 31 | 27 | 24 | 22 | 21 | 20 | 19 |

(Conway-Kochen: 17 bases; Peres: 16.  On both the rule fails in every
one of 20,000 sampled directions with one of the events present, and the
left-hand side is at least 1.5.)

Exactly ten bases
-----------------

Then n <= 30, and E' + S2 >= 39 is added to the SAT problem as a
cardinality constraint (`~/ks-results/agents/p6/bases.diff`, option
`-K`; the encoding was checked against unconstrained runs at orders 21
to 23).

| n | structures | outcome |
|---|-----------|---------|
| up to 25 | 4390 | no squarefree non-colourable completion at all; library not used |
| 26 | 18 | 67 completions, all unembeddable (z3) |
| 27 | 7 | all completions contain a library graph |
| 28 | 3 | one done; two running, no candidate so far |
| 29 | 1 | running, no candidate so far |
| 30 | 1 | running (ten disjoint bases: needs 39 of the 45 pairs joined); 66 candidates so far, all unembeddable by z3 and the sign test |

So a system with exactly 10 bases has 28, 29 or 30 rays.  The open cases
were stopped after 10 to 25 minutes each without a candidate; no estimate
of what they need.

Remarks
-------

 * The earlier inequality T f + E' q >= 1 with f = z + 3q charges every
   base for its three pairs.  Here a base is charged only for rays it
   shares.
 * Sharper would be to rescue a failure by switching a conflicting ray
   to a base-mate; that needs a supremum over local configurations and
   was not done.  No single-threshold rule proves T >= 11: the 30-ray
   case would need a bound above 45.
 * Effect on the search: with the constraint the 10-base structures of
   order 24 take 7 s instead of 187 s.  For 11 or more bases it binds
   only when the bases are nearly disjoint.
