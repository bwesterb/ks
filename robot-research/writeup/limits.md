Limits: what no argument of a given kind can prove
==================================================

Notes from 19 December.  Uncertified; hand proofs unchecked unless a
Lean proof is named.  Directories `~/ks-results/agents/<name>` are
outside the repository.

The lower bound from the search is 28.  Four kinds of argument that do
not enumerate were pushed until they stopped, and each has a ceiling
well below that.

| kind of argument | cannot prove more than | why |
|------------------|------------------------|-----|
| uses the graph only (topology, cohomology, proof complexity) | 17 to 20 | non-colourable squarefree graphs exist from 17 vertices and look like the real systems |
| works over every field | 20 | a 20-vertex graph embeds over C with the bilinear form |
| arithmetic of rational coordinates | 17 mod 4, 22 mod 8, 24 mod 16, 25 or 26 mod 32 | see arithmetic.md |
| random rotation and a colouring rule | 10 bases, about 16 rays | see ten-bases.md |

So a proof that 31 is the minimum has to use the ordering of the reals.

Graph-only invariants (`topo`)
------------------------------

 * Hom and box complexes carry no obstruction: the target of a
   010-colouring folds to a point.
 * The Cech obstruction of Abramsky, Mansfield and Barbosa, for the
   cover by bases and loose edges, is exactly: is "p_a + p_b + p_c = 1
   for every base" solvable over Z?  That is a question mod 3.  It
   vanishes on Conway-Kochen 31, Peres 33 and the 37 rays with entries
   0, +-1, +-2.
 * It does not vanish on a 19-vertex squarefree non-colourable graph: 13
   bases with weights (1,2,1,2,2,1,1,2,1,2,1,2,2) that sum to 0 mod 3 at
   every vertex and to 20 in total.  So parity proofs mod 3 exist
   combinatorially in dimension 3; no known real system has one.
 * Nullstellensatz degree (base equations times monomials): the real
   systems need degree 3 to 4 mod 2 and mod 3 and more over Q; the same
   profile occurs at 19 and 20 vertices.

Other fields (`ffield`, `herm`)
-------------------------------

Minimum size of a non-colourable set of non-isotropic points of PG(2,q)
with the form x^2 + y^2 + z^2:

| q | 3 | 5 | 7 | 9 | 11 | 13 | 17 | 19 |
|---|---|---|---|---|----|----|----|----|
| minimum | none | 20 | 22 | 21 | 20 | 23 | 24 to 31 | 23 |

 * The lower bounds rest on the completeness of our lists of squarefree
   non-colourable graphs up to 23 vertices.
 * None of these sets embeds over R (sign test).  Each is specific to
   its characteristic: the ideal of the embedding equations over Z, with
   the non-degeneracy conditions inverted, contains exactly the constant
   p.
 * The exception is the graph B = `S???C@_SCOC_A_EAAa@E?gF?EGpPDAQ__`
   (20 vertices, 40 edges, 10 bases, 20 automorphisms).  It embeds in
   C^3 with the bilinear form, by non-isotropic vectors; the coordinates
   need a fifth root of unity and a root of x^4 + x^2 - 1.  Among all
   squarefree non-colourable graphs on at most 21 vertices it is the
   only one.
 * B does not embed with the Hermitian form.  On 12 of its vertices,
   after normalising and taking cross products, one remaining inner
   product is
   -(1 + 3s + 3s^2 + s^3 + ts + 3ts^2 + 2ts^3 + t^2 s^2 + t^2 s^3)
   with t = |x0|^2 and s = |x1|^2
   (`../experiments/graph-B-hermitian.py`).  Bilinearly t and s are
   squares of complex numbers and may be negative.
 * None of the 12,339 squarefree non-colourable graphs on 17 to 21
   vertices embeds in C^3 with the Hermitian form (Singular).
 * Conway-Kochen 31 embeds in F_p^3 for every prime from 7 to 47; Peres
   33 exactly when 2 is a square.  The 31 candidates of order 25 do not
   embed over C.

Rigidity and saturation (`rigid`)
---------------------------------

**Collapse lemma.**  Let G be a graph that is not 010-colourable and p a
map from its vertices to rays that sends edges to orthogonal pairs (not
necessarily injective).  Then the image of p is a Kochen-Specker system.
Proof: a colouring of the image composed with p colours G.

**Saturation.**  There is a Kochen-Specker system of minimum size with
graph G such that every such map of G is injective and has orthogonality
graph exactly G.  It has real algebraic coordinates.

Rigidity (finitely many such maps up to rotation) does not follow: a
compact family without degenerations is not excluded.  The three known
systems tested are infinitesimally rigid (rank 2n - 3).  As a filter
rigidity is empty: of 100,530 sampled library-free completions at order
23, 35 are not generically rigid; none at orders 19 to 22 or among the
candidates of orders 25 and 26.

Systems as glued incidence theorems (`circuits`, `glue`, `glue2`)
----------------------------------------------------------------

 * Call a squarefree graph of minimum degree 3 a *theorem* if it embeds
   generically with one more degree of freedom than the count 2n - 3 - m
   predicts.  There is 1 on 10 vertices (the Petersen graph: three rays,
   their cross products, and the altitudes), none on 11 to 13, 2 on 14
   and 9 on 15.  Numerical.
 * These 12 cover every ray and edge of the 18 systems tested other than
   Peres 33, which contains only three Petersen graphs.  Conway-Kochen
   31 contains 39 copies; 3 cover its rays, 6 its edges.
 * Of the 1104 candidates of orders 25 and 26, 1097 contain none.
 * As a generator: from 247,664 seeds (triangles with cosines from 100
   algebraic values, field grids, specialised theorems), closure under
   cross products up to 180 rays, then the exact smallest non-colourable
   subset.  3167 non-colourable sets, none with a non-colourable subset
   of at most 30 rays.  Conway-Kochen 31 comes out of 539 seeds.
 * By-products, checked in exact arithmetic: Kochen-Specker sets with 37
   rays over Q(sqrt 2, sqrt 3), 39 over the cubic field of discriminant
   -23, 43 over Q(sqrt 5).  Minimal within their closure only.

Signs on partial graphs (`signsearch`)
--------------------------------------

The sign test (embeddability.md) was put inside the SAT solver.

 * On structures with 14 or 15 bases the bases alone are refuted; with
   10 or 11 bases a refutation needs 3 to 6 further edges; with 8
   disjoint triangles 8 to 17.
 * 1180 minimal sign-unsatisfiable subgraphs are 128 graphs up to
   isomorphism; two on 10 vertices make up half, ten make up 82%
   (`../experiments/sign-patterns/`).
 * Matching the first five to ten on partial assignments prunes as much
   as the sign test itself: 1.7, 2.3, 2.8, 3.2 times fewer backtracks at
   orders 23 to 26 on structures with many bases, 1.1 to 1.5 in time.
   Sparse structures gain at most 1.2.
 * The 128 patterns replace the library of Li and Ganesh as final filter
   at order 22 and on part of order 24.  Only the first ten have a z3
   proof.

Cost of the plain search
------------------------

Order 27: about 630 CPU-hours for the bulk (range 450 to 1300), plus
the 3038 structures with at most 12 bases, which can take hours each.
In practice the main pass took 47 hours on 18 processes, on a machine
shared with other work.  Order 28: 6000 to 13,000 CPU-hours.

A solver written for this problem (`../experiments/bulk-solver/`,
reviewed by a second agent, which found no soundness bug) is 4 to 6
times faster on random parts of orders 24 to 27: all of order 23 takes
22 s instead of 112.  On sparse structures it varies: 1.7 times on one, 7
to 18 times on three of the slowest of order 27, where the old program
took 28 to 31 hours on a busier machine.  It would bring order 28 to
about 850 CPU-hours plus the sparse structures, which are not timed yet.
The growth stays at about 16x per order: about 15,000 CPU-hours at order
29 and 250,000 at order 30, the last uncertain by a factor of 2 to 5.

Near the known systems (`swap`)
-------------------------------

22 December, unreviewed.  Let C be the system of Conway and Kochen.  A
Kochen-Specker system with at most 30 rays, however it is rotated
against C, has

 * at least 7 rays that are not in C (so at most 23 in common), and
 * at least 4 rays that are orthogonal to at most one ray of C.

For the system of Peres and at most 32 rays the second statement also
holds, and the first with 6 instead of 7.  Computed by SAT with exact geometry; it is evidence that 31 is a
local minimum and says nothing about systems far from C.

Approximate orthogonality (`tolerance`)
---------------------------------------

Count rays as orthogonal when |<u, v>| <= eps, and let b(eps) be the
least size of an uncolourable set.  This is a lower bound for the size of
a Kochen-Specker system, and equal to the minimum for small eps.  But n
rays equally spaced on a suitable cone are uncolourable with n eps close
to pi/sqrt 3, so a bound of 27 or 28 needs eps < 0.066, and there it
costs more than the exact search.  Numerical; `../IDEAS.md`, eighth
round.
