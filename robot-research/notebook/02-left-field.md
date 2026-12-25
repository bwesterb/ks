Second round: threads from left field
=====================================

[index](../IDEAS.md) | [previous](01-ideas-and-census.md) | [next](03-paths.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

**Changed since:**

 * Thread 15: the arithmetic bound 17 became 25
   ([arithmetic.md](../writeup/arithmetic.md)).
 * Thread 18: at least 9 bases became 10 (Lean) and 11
   ([bases.md](../writeup/bases.md)).
 * The paths listed at the end were followed in [round 3](03-paths.md).

Six threads, one subagent each; raw work in `~/ks-results/agents/t1` to
`t6` and `lp` (not in the repository).

| # | thread | outcome |
|---|--------|---------|
| 15 | Arithmetic: colourings from parity (2-adic) | theorems for rational systems, bound 17; nothing for sqrt 2 |
| 16 | Search over proofs of non-colourability | no: proofs are short but not local |
| 17 | Fractional chromatic number and linear programming | no bound; a semidefinite test for embeddability |
| 18 | Covering the sphere by failure regions | bound 16; edge constraint for few bases |
| 19 | Smaller system in other number fields | nothing below 31; exact only for small master sets |
| 20 | Extremal sandwich (edges) | fails; a linear program for embeddability |
| 21 | That linear program inside the search | no early pruning; exact certificates for all candidates of orders 25 and 26 |

![Number of orthogonal pairs against number of rays: densest drawable graphs, sparsest uncolourable ones, candidates and the two known systems](../writeup/img/edge-sandwich.svg)

 * 15.  Write a primitive integer ray by its number of odd coordinates.
   All integer rays except those with three odd coordinates are coloured
   by: one odd coordinate, colour 1 iff it is the first; two odd
   coordinates, colour 1 iff the even coordinate is not the first and the
   product of the two odd ones is 1 mod 4.  (Hand proof by the agent;
   checked here on the 765 such rays with coordinates up to 6.)  So a
   system over Q, or over a field that embeds in Q_2, contains a ray with
   three odd coordinates, orthogonal triples of all three parity types, and
   (known before) a ray with norm divisible by 3.  The quotient mod 4 has
   28 classes and its smallest non-colourable part has 17: at least 17 rays
   from arithmetic alone (computed).  The argument needs 2 unramified, so
   it does not apply to Q(sqrt 2), where the system of Peres lives.
   Closest earlier work found: Ben-Zvi, Ma, Reyes (arXiv:1509.03618);
   Cortez, Morales, Reyes (arXiv:2211.13216).  Not a literature review.
 * 16.  Every one of about 20,000 non-colourable graphs is refuted by a
   case split with 5 to 13 leaves and depth 3 to 5, never by propagation
   or one assumption.  Each leaf uses 60 to 80% of the vertices; only 5 to
   19% of derived "not both 1" constraints are 8-vertex bugs.  In the
   31-vector system each "this vertex is 0" argument uses about 25 vectors
   and 17 are in all three.  141 proof shapes among the candidates of
   order 26.  All 17 rational embeddable systems found share one shape: a
   triangle in which each vertex fails after a short chain of case splits
   (Peres: a longer variant).
 * 17.  Non-colourable implies fractional chromatic number above 3, not
   conversely (Yu-Oh completed by cross products: colourable, 35/11).
   Peres 13/4, Conway-Kochen 16/5, candidates of order 25 all 13/4: no
   separation.  Every embeddable graph has at most 2 + sqrt 2.
   Semidefinite test: M_uv = (3<u,v>^2 - 1)/2 is positive semidefinite, is
   -1/2 on edges, and M_ua + M_ub <= 1/2 for an edge ab.  Numerically it
   excludes 31 of 31 candidates of order 25, 396 of 398 of order 26, 48 of
   the 64 graphs only Singular decided, and almost no library graph.
 * 18.  Colour 1 the rays within 45 degrees of a direction u: a basis fails
   on exactly 3/sqrt 2 - 2 = 12.1% of the sphere, so at least 9 bases
   (this is the covering lemma of Li and Ganesh).  No rule of this kind
   beats 9, by the bound 0.2953 on sets without orthogonal pairs.  With a
   lower threshold: T f(t) + E' q(t) >= 1 for T bases and E' edges outside
   bases; 9 bases need at least 35 such edges, 10 bases at least 9
   (constants from high-precision integrals, to be certified); pairwise
   disjoint bases need at least 30 (Monte Carlo only).  Best bound on the
   number of vectors: 16.
 * 19.  Exact, by implicit hitting set with SAT and with integer
   programming: 31 is the minimum inside the integer rays with coordinates
   up to 2, 3 and 4; 33 inside a 289-ray set over Q(sqrt 2); nothing up to
   30 in two sets over Q(sqrt 3), in sets over Q(sqrt 11) and Q(sqrt 13),
   or in 184 sets {0, +-1, +-t, +-t^2} with t a root of a small polynomial.
   Larger sets (cubic, quartic, closures up to 23,000 rays): heuristic
   upper bounds only, 31 or 33 when they contain the known systems.
   Every set below 33 found is the Conway-Kochen graph (71 edges, 17
   bases).
 * 20.  Without library the sparsest non-colourable graphs have 35, -, 39,
   40, 43, 44, 45, 48 edges at orders 17 to 24 (exact), an excess over
   2n-3 as low as 2: the excess of at least 4 seen on candidates is an
   effect of the library.  Densest embeddable graphs: 16, 18, 21, 24, 26,
   28 edges at orders 10 to 15 (exact).  Edge counts overlap from order 19.
   Conjecture from master sets: an embeddable graph on 25 vertices with 16
   triangles has at most 49 edges.
 * 20, 21.  Linear program in y_uv = <u,v>^2: y = 0 on edges; for a
   triangle T and w outside, the y_wx for x in T sum to 1; for an edge ab
   and any w, y_wa + y_wb <= 1.  Extra cuts: y_wa + y_wb <= 1 + s/2 +
   y_ab/(2s) for any a, b, w and s > 0; sum z_u z_v (y_uv - 1/3) >= 0 for
   any z.  With the first cut all 31 candidates of order 25 and all 1067
   of order 26 have exact rational certificates of about 1 kB, checked by
   a 90-line program.  Without the library of Li and Ganesh it refutes
   every solution up to order 22 and all but one at 23 (2366 patterns,
   growing 8x per order; 23x slower than the library at order 24).
   No early pruning: if the triangles are pairwise disjoint the program is
   always feasible, whatever the extra edges; on bare structures it kills
   1.3 to 7.5% at orders 21 to 24, only the densest; as a relaxation it
   costs 150 ms per structure against under 1 ms for SAT.
 * Lemma used above: if a non-colourable graph on n vertices has a
   realisation with parallel vectors, identifying them gives a smaller
   Kochen-Specker system.  So for candidates below the minimum the
   non-parallel conditions are not needed.
 * Symmetric search, order 29: no Kochen-Specker graph with an involution
   with at most 9 fixed vertices (21,674,354 invariant structures, 11.8
   CPU-hours, 665 candidates, all unembeddable; logs in
   `~/ks-results/run29`).  Uses confirmed obstructions only.  Order 30 and
   reruns of the conditional classes were started after it.

Paths left to explore
---------------------

Could change the growth of the search:

 1. Parity labels inside the search.  For systems over Q every ray has one
    of 28 residue classes mod 4, orthogonal rays have orthogonal classes
    and bases have one of three types.  First test: the fraction of basis
    structures of orders 22 to 24 that admit a labelling, and how it
    changes with the order.  Would give: Conway-Kochen is the smallest
    rational system.
 2. Signs.  The linear program is blind to the library graphs, perhaps
    because their unembeddability is in the signs of the inner products.
    Triples of vectors have an orientation: look for obstructions as
    unrealisable oriented matroids of rank 3.
 3. Points and polar lines.  A vector is a point of the projective plane
    and a line (its orthogonal complement); orthogonality is incidence.
    Enumerate by the longest lines (vertices of high degree) first instead
    of by triangles first; the structures with few triangles might be easy
    in that order.  Speculative.

Restricted theorems:

 4. The arithmetic of idea 15 for Q(sqrt 2), where 2 ramifies.
 5. Fields of definition: compute with Singular the coordinate fields of
    small rigid embeddable graphs.  If only Q and Q(sqrt 2) occur, 1 and 4
    come close to the full statement.
 6. The minimum number of bases of a Kochen-Specker system, between 9 and
    14 and independent of the number of vectors.  A bound above 9 removes
    the sparsest structures at every order.
 7. Two non-adjacent vertices both with fixed colour 1 need at least 25
    vertices?  Then a minimal system below 31 is 3-connected.

Constructive:

 8. One SAT problem for a squarefree graph on 27 to 30 vertices admitting
    the proof shape shared by the rational systems (idea 16), with the
    embeddability tools as a check.

Consolidation:

 9. Finish order 26: degree split for the most symmetric sparse structures
    and the edge constraint of idea 18 once its constants are certified.
10. Linear certificates for all candidates; the semidefinite test as a
    cross-check on what rests on Singular alone.
11. Review `symmetric/kssym.cpp` and the hand lemmas on symmetries.
12. Order 27 with proof logging; a costed plan for 28 to 30 (roughly 10^6
    to 10^7 CPU-hours at the measured growth).

Suggested order: 1 and 5 together, 2 as the long shot, 9 to 11 in any
case.

*Added 25 December:* credits, all in [literature](../writeup/literature.md#known-before-us).
Thread 15: weight 1 in Godsil and Zaks (1988) and Meyer (1999).  Thread
17: the bound 2 + sqrt 2 is claimed as a theorem, arXiv:2610.27523.
Thread 18: a random rotation also in Williams and Constantin
(arXiv:2403.05230; at least 10 rays).  Thread 19: coordinates up to 2 in
Arends (2009), up to 3 in Kernaghan (arXiv:2603.16988).
