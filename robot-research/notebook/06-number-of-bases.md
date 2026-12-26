Sixth round (20 December): raising the bound on the number of bases
===================================================================

[index](../IDEAS.md) | [previous](05-more-left-field.md) | [next](07-reassessment.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

**Changed since:**

 * The greedy constants, numerical in the first entry, are certified in a
   later one of this file.

 * Greedy rule (~/ks-results/agents/measure, NOTES.txt).  Sort rays by
   decreasing x_v = <u,v>^2 and colour a greedy maximal independent set.
   The only failure is a base with no chosen ray, and then each of its
   rays e_i has a neighbour w outside the base with x_w > x_{e_i}.  So
   sum over bases of G(d1,d2,d3) >= 1 with d_i = deg(e_i) - 2 and G the
   supremum over d_i lines in each plane e_i-perp of the probability of
   that event.  Hand proof, short; checked by Claude.  G(inf,inf,inf) =
   3/sqrt2 - 2 = 0.1213; G(2,2,2) >= 0.0933; (1,inf,inf) about 0.061.
   Constants numerical only (lower estimates of a supremum).
   T = 10, n = 30: left side 1.0014, 0.9964, 0.9915 for E' = 45, 44, 43:
   the open case E' = 43 would be excluded, by 0.9%, uncertified.
   T = 11..14 disjoint: E' >= 33, 34, 35, 36 (table: 31 26 24 22).
   Prunes sparse search graphs where the earlier inequality does not
   (T = 11: 172/276 against 43; T = 12: 20/176 against 0); complementary.
   Negative: failures are not forced to be multiple (minimum 1); finite
   test directions add nothing beyond non-colourability; adapted
   measures give nothing.
   Side remark: with t = 1/2 the bases must cover the sphere by copies of
   {max x_i <= 1/2}; 13 of the Peres bases do; covering number between 9
   and 13.

![The failure regions of 10, 11, 12 and 13 bases on the sphere; only 13 bases leave nothing uncovered](../writeup/img/covering.svg)

 * Covering, not area (~/ks-results/agents/cover2, NOTES.txt).  Nothing
   proved for T = 10..12.  Numerical: at t = 1/2 there are no join
   events, so T copies of K = {max x_i <= 1/2} must cover the projective
   plane.  Best found: 10, 11, 12 copies leave 8.0%, 3.7%, 2.8%
   uncovered (later: a better optimiser leaves 1.8% with 12);
   13 cover exactly (13 of the Peres bases).  So cov(K) = 13
   numerically: T >= 13 would follow from a proof, with no search, and
   13 is this method's ceiling.  With joins, ten bases at t = 0.47..0.495
   need more lens area than 45 joins provide.
   Hand-proved (unchecked): cover iff rims covered (a 1-D problem on 3T
   circles); rim inequality T z - 1 >= Phi at t = 1/2; "Phi > 0.2132 for
   every ten bases" would give T >= 11 (smallest found 0.345).
   Fail: re-weighting u (fractional covering number is exactly 1/z),
   Euler characteristic, second-order Bonferroni (factor 4 short),
   brute-force certification (about 7e6 rotations at 0.5 degrees).
 * Upper bound on joins (~/ks-results/agents/frames, NOTES.txt).  A
   k-clique is k pairwise disjoint, pairwise joined bases; strict if its
   3k rays contain no other base.  R1: no strict 7-clique (45,818
   classes enumerated, mass formula checked; 44,656 killed by the
   library, 1,157 by 180 new unembeddable 6-classes (sign test and
   Singular), 5 by z3/Singular).  R2: no 8-clique at all; a non-strict
   7-clique exists over Q(t), t^3 - 2t^2 - 1 = 0 (21 rays, 11 bases).
   Consequence: 10 disjoint bases on 30 rays with E' >= 42 contain a
   strict 7-clique, so E' <= 41, against E' >= 43 from the sharper hand
   inequality.  This closes the last ten-base case: AT LEAST 11 BASES,
   resting on the sharper inequality (hand proof, numerically enclosed
   constants), the searches at n <= 29, and R1 (uncertified).  The
   stalled SAT run for E' = 43 is no longer needed (left running as an
   independent check).
   For T >= 11 joins alone exclude nothing: strict examples with 11
   disjoint bases and 36 joins, 12 with 40.  Usable clauses: join graph
   of disjoint bases is K8-free, and K7-free when no further base is
   allowed; w6.g6 has 180 new unembeddable 18-vertex graphs.
   Sanity: CK31 has 20 joins, largest joined disjoint clique 3; Peres
   24 joins, clique 2.
 * Greedy inequality as a solver constraint (~/ks-results/agents/
   greedysat, NOTES.txt).  No speed-up.  CPU ratio with/without at
   T = 11: eager tight encoding 7.9, 4.1, 2.15, 1.30 at orders 23, 24,
   26, 27; coarse 1.3-1.7, 1.41, 1.2, 0.97; lazy (clause per failing
   model) 1.0 throughout.  Removes 25-60% of models at T = 11 but time
   does not follow the model count; barely bites at T = 12, 13.
   Where the time goes at order 23 (solving CPU by T = 10..17): 2.5,
   40.9, 66.5, 38.1, 16.6, 3.2, 1.1, 0 s: T <= 13 is 88% of solving
   time with 43% of the structures.  Order 27 samples: 126 structures
   with T = 11 (6 took 44 s), 2,904 with T = 12 (6 took 246 s).
 * Greedy constants certified (~/ks-results/agents/greedycert,
   NOTES.txt, table.json).  Inequality re-derived, no flaw.  Upper
   bounds by a partition of the sphere (each plane's quadrants decouple;
   1 to 3 angles per term) plus branch and bound in doubles with
   explicit outward margins (no directed rounding): (3,3,3) <= 0.100304,
   (2,3,3) <= 0.097743, (2,2,3) <= 0.095419, (2,2,2) <= 0.093342,
   (1,inf,inf) <= 0.060676; all 84 patterns with d_i in {1..6, inf}.
   Ten disjoint bases on 30 rays: left side 0.9930 (E' = 43), 0.9979
   (E' = 44), <= 0.9935 (E' <= 42); only E' = 45 survives (1.0030), and
   that is a 10-clique, excluded by the frames result.  So the n = 30
   case of "at least 11 bases" now has a second route that does not use
   the sharper threshold inequality.  Partition argument is a hand proof
   checked by Monte Carlo only.

![Left side of the greedy inequality for ten disjoint bases: below 1 unless all 45 pairs are joined](../writeup/img/greedy-ten.svg)

 * Computer proof of the covering bound (~/ks-results/agents/cover3,
   NOTES.txt): not feasible.  Slack: T copies of the region enlarged by
   eps cover from eps* = 2.5, 1.7, 1.2 degrees for T = 10, 11, 12
   (numerical; optimiser validated by finding a 13-cover from random
   starts).  Rigorous branch and bound over SO(3)/O: 4 and 5 copies
   certified not to cover (1.4e5 and 8.1e7 nodes); estimated 2e17 nodes
   for 8 copies, 1e21 for 9, 1e24 for 10; ideal accounting 300 to 3000
   core-years for T >= 11, a factor 1e3 more per further copy.
   Certified by-product: the 1-degree collar of a copy cannot be covered
   by 3 others.  No local obstruction with fewer than 9 neighbours.
   Suggestion not tested: use the KS structure (>= 39 of 45 pairs
   related) to cut the parameter space.
 * Base-level generation instead of SAT on sparse structures
   (~/ks-results/agents/sparsealg, NOTES.txt): fails, at least 100
   times slower.  Diagnostic: nearly every SAT model on sparse
   structures already contains a library graph within 4 or 5 bases, but
   that is not where the time goes: order 23, T = 11 takes 39 s with the
   library and 42 s with none; an order-26 structure replayed with all
   its obstruction clauses loaded up front is still one 64 s UNSAT call.
   The cost is the UNSAT proof about colourings and join counts.
   Partial join patterns are sparse and embeddable (only 17-19 of 46-48
   pairs must be joined at order 26, T = 11), so hereditary pruning does
   not bite: 1e7 to 1e9 patterns per structure at 9-10 bases.  Nothing
   is rigid before 6-7 of 11 bases.  Untested suggestion: shorten the
   UNSAT proof (symmetry of free bases, cube-and-conquer).

 * Symmetry handling on sparse structures (agent symsparse, 21 December;
   ~/ks-results/agents/symsparse).  No change of growth.  ksr already
   generates all colouring clauses up front and has one lex-leader per
   nauty generator; 90 to 99.6% of the models found are pairwise
   non-isomorphic, so stronger breaking has nothing to remove (more group
   elements: slower, down to 0.04; complete lazy breaking: 0 to 14 extra
   constraints ever needed).  What helps is the VARIABLE ORDER of the
   lex-leaders: "vertices in many bases first", untruncated
   (-LL 1 -LT 0 -LO 3) gives 1.26 to 4.32x on the seven timed structures
   (1416 s -> 826 s, 1.71x), 2.13x on a 10-structure sample of order 27
   T = 12 and 1.79x on 17 structures of order 26 T = 11; the four slowest
   (390 to 600 s) get only 1.4 to 1.6x.  Orders differ by up to a factor
   40 on one structure and the effect is irregular and unexplained.
   Obstruction images under the generators (-G 5000): models drop 3 to
   5x, time 1.2x.  Case splits on degree: all lose (0.13 to 0.61).
   Validated (order 3, no library, all models) against ksr on all
   T = 11, 12 structures of orders 21 to 23: identical.

 * Cube-and-conquer on sparse structures (agent cubesparse, 21 December;
   ~/ks-results/agents/cubesparse).  No factor 3.
   Lookahead split on 8 to 12 edge variables, a NEW solver per cube:
   0.46 to 0.59 of base CPU on the five order-26 structures above 60 s;
   0.51, 0.76, 0.97, 1.01 at order 27 T = 12; loses below about 10 s.
   Conflict counts change by 0 to 15%: the gain is cheaper conflicts in
   small solvers, not a shorter proof, and does not grow with difficulty.
   About 20 solver options and three cardinality encodings: within
   +-20%.  The lookahead score matters most (0.55 against 1.0) and the
   good one counts implied auxiliary literals (counter, lex-leader).
   Useful by-product: bounded cubes of about a second, resumable through
   "Q" lines, at 0.7 to 0.8 of base CPU.  Diagnosis: the work is finding
   thousands of non-colourable completions (700 to 5000 conflicts each),
   each killed by one library clause; the final UNSAT call is negligible.
   Validated against ksr at orders 21 to 23 (T = 11, 12): identical.
   Samples (with a first plain stage of 100,000 conflicts): order 26
   T = 11, 18 structures, 1996 s -> 1277 s (0.64); order 27 T = 12, 10
   structures, 398 s -> 312 s (0.78).  Bounded cubes with a budget of
   100,000 to 400,000 conflicts: 0.54 to 0.60 on s.159, s.326, s.308,
   largest piece 1.5 to 9 s.  Not combined with the lex-leader order.

*Added 25 December:* searched for a published bound on the number of
bases; found 9 ([literature](../writeup/literature.md#number-of-bases)).
