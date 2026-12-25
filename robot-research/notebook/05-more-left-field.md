Fifth round (19 December): more threads from left field
=======================================================

[index](../IDEAS.md) | [previous](04-sharper-inequality.md) | [next](06-number-of-bases.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

**Changed since:**

 * Within this file the last two entries supersede the earlier ones on
   3-connectivity, the arithmetic bound (b(16) = 24, b(32) = 25 or 26) and
   ten bases on 30 rays, which [round 6](06-number-of-bases.md) then closed.

![The largest bound each kind of argument can give, against 28 from the search and the known 31](../writeup/img/ceilings.svg)

 * Topological and cohomological obstructions (~/ks-results/agents/topo):
   clean negative.  Hom/box complexes carry no obstruction (the target
   folds to a point).  The Cech obstruction of Abramsky et al. reduces to
   solvability mod 3 of "one equation per base"; it vanishes on
   Conway-Kochen 31, Peres 33 and the 37-ray system, yet is non-trivial on
   a 19-vertex unembeddable graph (a mod-3 parity proof with 13 bases).
   Nullstellensatz/Sherali-Adams degree: real systems need degree 3 to 4
   mod 2 and mod 3 and more over Q, but the same profile already occurs at
   19 to 20 vertices.  Every invariant depends on the graph only and is
   non-trivial below 25 vertices, so none can reach the bound.  Uncertified.

 * Arithmetic at odd primes (~/ks-results/agents/oddp): theorems, no bound.
   Proved: for pairwise orthogonal primitive integer vectors the product
   of the norms is a square (det^2), and if p divides one norm it divides
   at least two.  p = 3: the rays with 3 not dividing N are 010-colourable
   (known: Ben-Zvi-Ma-Reyes, Cortez-Reyes), and stay so after adding any
   set of rays with 3 | N without an orthogonal pair.  Hence a rational KS
   system contains two orthogonal rays with 3 | N, and rays with N/3 = 1
   and = 2 mod 3 (or 9 | N).  p = 5, 7: only the rays of nonzero square
   norm are colourable by residue; no analogue from p = 11 on.  The 2-rule
   and the 3-rule cannot be merged.  Arithmetic bound b(m) = smallest
   non-colourable subgraph of the residue graph mod m: 17 for m = 4, 12,
   20, 28, 36; between 17 and 23 for m = 8 (open; the only place this can
   still gain, since the form is anisotropic only over Q_2).

 * Rigidity by degeneration (~/ks-results/agents/rigid): proves saturation,
   not rigidity; no pruning.  Collapse lemma: if G is not 010-colourable,
   the image of ANY map V -> P^2 sending edges to orthogonal pairs (not
   necessarily injective) is a KS system with at most n rays.  Hence there
   is a minimum system S* with graph G* such that every such map of G* is
   injective with graph exactly G* (no edge can be added, no two rays
   merged), with real algebraic coordinates.  Rigidity itself has a gap
   (a compact family without degeneration is not excluded).  Numerically
   Conway-Kochen 31, Peres 33 and ck37 are infinitesimally rigid and
   saturated.  As a filter, "generically rigid" removes nothing at orders
   19 to 22 and 0.035% of library-free models at order 23: non-colourability
   already forces more edges than rigidity.  Hand proofs unchecked.

 * 3-connectivity at 30 (~/ks-results/agents/p7/o24): 2,172,111 of
   2,172,114 order-24 structures done, no candidate; three sparse
   structures (8 disjoint triangles; two with 9 bases) still running.

 * Gluing catalogue theorems as a generator (~/ks-results/agents/glue):
   nothing below 31, but the search was thin.  Conway-Kochen 31 contains 39
   catalogue copies (6 of the 12 types); 3 cover all rays, 6 all edges; its
   Petersen copy is the altitude configuration with all |cos| = 1/3.  Blind
   beam search (3 states per vertex count) reached 4 copies in 21 minutes:
   90 non-colourable glued graphs on 23 to 30 vertices, all unembeddable
   (numerically and by the sign test).  Conway-Kochen needs 6 copies and
   was not regenerated, so the generator is not validated.  Needs an
   enumerator about 100 times faster; the natural one is geometric (once
   the parent is rigid, new rays are cross products).

 * Finite fields (~/ks-results/agents/ffield): no system below 31, one
   structural fact.  Minimum non-colourable subset of the non-isotropic
   points of PG(2,q): none for q = 3; 20, 22, 21, 20, 23, 23 for q = 5, 7,
   9, 11, 13, 19; between 24 and 31 for q = 17.  None of these sets embeds
   over R (sign test).  Each is characteristic-specific (the embedding
   ideal over Z contains exactly the constant p), except one 20-vertex
   graph B = S???C@_SCOC_A_EAAa@E?gF?EGpPDAQ__ (40 edges, 10 bases) that
   embeds over C with the bilinear form (needs a 5th root of unity and a
   root of x^4+x^2-1, never real).  So a field-independent algebraic
   argument cannot prove more than 20.  Conway-Kochen 31 embeds in F_p for
   all primes 7 to 47; Peres 33 exactly when 2 is a square.  The 31
   order-25 candidates do not embed over C either.  Unreviewed.

 * Hermitian form (~/ks-results/agents/herm): the 20-vertex graph B does
   not embed in C^3 with the Hermitian form.  Exact certificate on 12 of
   its vertices: after forcing vectors as Hermitian cross products, one
   remaining inner product is minus a polynomial in |x0|^2, |x1|^2 with
   positive coefficients.  (This also re-proves non-embeddability in R^3.)
   None of the 12,339 catalogue graphs on 17 to 21 vertices embeds
   Hermitian (Singular, with conj(x) as independent variables; B is the
   only one needing the positivity argument).  No Hermitian KS set below
   31 found.  Literature: Li-Bright-Ganesh state 24 for the complex case.

 * Arithmetic bound mod powers of 2 (~/ks-results/agents/mod8): b(8) = 22
   exactly (witness with 13 triangles, 47 edges; UNSAT at 21 by a
   fibre-wise CEGAR over the image in G(4), about 3,170 core-seconds, no
   proof log, K = 20 and 21 not cross-checked).  22 <= b(16) <= 24.
   22 <= b(32) <= 31; none of the 37 sets of size 24 to 26 found in G(16)
   lifts to G(32) with up to 2 extra vertices.  b(m) is a valid bound
   (no self-orthogonal class when 4 | m; collisions only shrink the
   image).  So the sequence 17, 22, (22..24), ... grows; its limit is the
   minimum size of a KS system over the 2-adic rationals, at most 31.
   Below the real bound for now; a tower search would be needed to pass 27.

 * Sign test on partial graphs (~/ks-results/agents/signsearch): a slowly
   growing constant factor, not a change of growth.  As a SAT call at
   solver fixpoints it cuts backtracks 1.02, 1.07, 1.16, 1.46, 1.79 at
   orders 19 to 23 but costs 1000 times the solving.  Its content compiles
   into patterns: 1,180 minimal sign-UNSAT subgraphs give 128 graphs up to
   isomorphism; 2 (on 10 vertices) cover 50%, 10 cover 82%.  Matching the
   top 5 to 10 on partial assignments (CaDiCaL ExternalPropagator, ksp.cpp)
   gives the same pruning: backtracks 1.66, 2.25, 2.84, 3.19 lower at
   orders 23 to 26 on the dense bulk, measured solve-time gain about 1.1,
   1.25, 1.5, 1.5.  Sparse structures gain 1.0 to 1.2 (cores there need 4
   to 17 extra edges).  The 128 mined patterns alone replace the Li-Ganesh
   library as a final filter at order 22.  Joint chirotope encoding
   assessed (about 10^7 clauses at n = 24), not built.

![Sign patterns save a factor 1.7 to 3.2 in backtracks and 1.1 to 1.5 in time at orders 23 to 26](../writeup/img/pattern-gain.svg)

 * Towards 11 bases (~/ks-results/agents/ten2): three of the four open
   10-base structures closed; n = 30 (ten disjoint bases) still running.
   New inequality T*Z + E'*Q* + N*sigma* >= 1 for the base-aware rule
   (offer the largest ray iff x1 > t1 or x3 < t3), with the shared-ray
   event corrected; at (t1, t3) = (0.483, 0.128): Z <= 0.0776211 (interval
   arithmetic), Q* <= 0.0052635, sigma* <= 0.0052408 (padded float64 with
   box enclosures).  For T = 10: E' >= 43 (n = 30), 41 (n = 29), 39
   (n = 28, two rays in two bases); margin 1.2% of Q*.  With these, n28a,
   n28b, n29 finish in under 30 s with no candidate, and also at K = 42
   (margin 3.6%).  n = 30: E' = 45 closed (28 s); E' = 43, 44 running.
   Hand proof not formalised; search uncertified.

 * Geometric generator (~/ks-results/agents/glue2): nothing with at most
   30 rays.  What works is seed -> cross-product closure truncated to at
   most 180 rays -> exact smallest non-colourable subset (ksmin).  247,664
   seeds (altitude triangles with cosines from 100 algebraic values and
   scans, field grids, specialised catalogue theorems), 329,645 master
   sets, 3,167 non-colourable, none with a non-colourable subset of at
   most 30 rays.  Conway-Kochen 31 regenerated blind from 539 seeds; Peres
   33 only from sqrt2 field seeds (not via the catalogue).  The beam search
   failed validation; nothing rests on it.  By-products, verified exactly:
   KS sets with 37 rays over Q(sqrt2, sqrt3), 39 over the cubic field of
   discriminant -23, 43 over Q(sqrt5).  Evidence, not proof: master sets
   are truncated heuristically, seeds need a coincidence within 3 steps.

 * Status, night of 19 to 20 December.  3-connectivity: the order-24 run
   is complete (2,172,114 structures, 0 candidates; the last structure,
   8 disjoint triangles, took 19,173 s), so a minimal KS graph on at most
   30 vertices is 3-vertex-connected (uncertified; kst.cpp unreviewed).
   Ten bases at n = 30: E' >= 44 closed (run with -K 44 finished, 5,611
   models, 0 candidates); only E' = 43 exactly remains, running.

 * 2-adic tower (20 December; ~/ks-results/agents/tower, NOTES.txt).
   b(16) = 24 exactly and 25 <= b(32) <= 26 (new 26-vertex witness with
   13 triangles and 54 edges).  UNSAT results are CaDiCaL runs without
   proof logs; cross-checked without symmetry breaking at K = 22, 23.
   Correction to the mod-8 notes: only a subgroup of order 384 of
   Aut G(8) (order 1536) comes from G(16), so each orbit needs up to 4
   lift tests; redone for all classes, conclusion unchanged.
   Why sets fail to lift: lifting from m to 2m is affine over F_2 and a
   set lifts iff every stress has even constant; the smallest stress is
   the square.  Every minimum set of G(8) contains 2 to 6 odd squares.
   Limit: O(3, Q_2) is compact, no Hensel bound on the level at which
   the tower stabilises, and the limit is the minimum over Q_2, which
   need not be real.  Verdict: the values 17, 22, 24, 25/26 gain 1 to 2
   per level while the lists grow about 16-fold per vertex; exact b(32)
   costs 100 to 150 core-hours, 28 is out of reach.  Route closed as a
   way to 31.
 * Ten bases at n = 30, E' = 43: both runs hit the 6-hour cap (5,322 and
   4,142 models, 0 candidates).  Open; resumable.
 * Order 27 run, 04:18 on 20 December: 1,605 of 24,000 parts, 44.6
   million structures, 156 candidates, all UNSAT by the sign test.

*Added 25 December:* over C there is now a preprint with 25
(arXiv:2612.27917) and an unreviewed archive with 27; F_3 and F_5 are in
Ben-Zvi, Ma and Reyes.  The catalogue of 12,339 graphs misses four on 20
vertices ([literature](../writeup/literature.md#where-the-literature-and-our-notes-disagree)).
