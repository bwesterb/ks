Fourth round (19 December)
==========================

[index](../IDEAS.md) | [previous](03-paths.md) | [next](05-more-left-field.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

**Changed since:**

 * Ten bases at n = 28 to 30 were closed in rounds [5](05-more-left-field.md)
   and [6](06-number-of-bases.md).
 * The cost of order 28 with the new solver is in [cost.md](../writeup/cost.md).

![Lower bounds on E' + S2 for 10 to 14 bases: 39, 31, 27, 24, 22 with one threshold, 40 and then 33 with a threshold per ray](../writeup/img/pairs-needed-later.svg)

 * Lean.  The ten-bases inequality, `10 <= T` and `E' + S2 >= 39` for
   T = 10 are proved (`lean-ten-bases/`); so is the reduction of geometric
   symmetries to the classes (n, p, F) of the symmetric search
   (`lean-symmetry/`).  No gap in either hand argument.
 * Sharper covering inequality (`~/ks-results/agents/ineq2`, numerical
   only).  Per-ray thresholds t_v >= 1/3 with constants clipped by "largest
   in its base": E' + S2 >= 40 for T = 10 and >= 33 for every T >= 11
   (was 31, 27, 24, 22 for T = 11..14).  Does not exclude T = 10: for
   n = 30 and a cubic outside graph the left side is 1.036.  On the two
   real systems the sum is 1.41 and 1.47 and the union bound loses 22 to
   25%, so the remaining slack is global, not local.  Rescue rules, two
   thresholds, a second direction and using n all gave nothing.  The
   margin for 33 is thin (1/Q(1/3) = 32.15) and the constants are suprema
   over angles; not certified.
 * Symmetric, order 30: p = 3 closed (the 6 graphs without an msolve
   check are refuted by the sign test); p = 2 open.
 * Ten bases at n = 28, 29, 30: four structures stopped after 6 hours,
   still producing completions; 144 candidates at n = 30, all unembeddable.
 * Systems as glued incidence theorems (`~/ks-results/agents/circuits`,
   numerical).  Conway-Kochen 31 has 12 independent stresses (edges minus
   2n - 3), Peres 9.  For the Conway-Kochen family they are spanned by
   "theorems" on 10 to 15 vertices: graphs that embed generically with one
   more degree of freedom than the count predicts.  There are 12 such
   graphs up to 15 vertices (Petersen = the altitude configuration; 2 on
   14; 9 on 15) and they cover all 18 non-Peres systems tried.  Peres has
   only 3 Petersens and needs 19-vertex circuits.  Of 1104 unembeddable
   candidates of orders 25 and 26, 1097 contain none of the 12.  The rule
   "excess k needs k theorems" would kill nearly every candidate but is
   unsound (Peres), so no lower bound comes of it; possible use: a
   generator of systems, by glueing 7 to 9 copies.
 * Cost of order 27 (`o27proj`): dense part about 630 CPU-hours (450 to
   1300), 0 candidates in 190 sampled parts with the 7,257-entry library;
   sparse structures (10 to 13 bases) can take hours each and neither the
   proved constraints nor automorphism images tame them.  Order 28: 6,000
   to 13,000 CPU-hours.
 * Best random-rotation rule (`~/ks-results/agents/optrule`, numerical).
   Among pure 0/1 functions the round cap is optimal (mesh search from 30
   seeds; level sets of quadratic forms v^T A v are elliptic caps or bands
   and do not beat it), and a pure function does not even give 10 bases;
   a Delsarte-type bound shows no pure rule excludes anything with 14 or
   more bases.  The gain is in using the base: "a base offers its largest
   ray iff x1 > 0.48 or x3 < 0.12; a ray is 1 iff every base through it
   offers it" gives, for 10 bases, E' >= 43 of 45 at n = 30, 40 of 44 at
   n = 29, 38 of 43 and 35 of 42 at n = 28.  Ten bases still not excluded
   (1.013 at E' = 45).  Margin for 43 is 1.1%; not certified.  Nothing
   gained for 11 or more bases.
