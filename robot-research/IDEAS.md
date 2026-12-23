Ideas towards 31
================

Brute force stops around order 27 or 28: the number of basis structures
grows about 6x per order and CPU time about 20x.  Below are the ideas to
get further.  Rule for experiments: test on orders 22 to 24 (17 seconds,
2 minutes and 20 minutes of CPU; known answer: no candidates) and judge by
the growth factor per order, not by a constant speedup.

| # | idea | first experiment | status |
|---|------|------------------|--------|
| 1 | Census: which structures cost the time and which ever have a solution (by number of bases, number of vectors in a single basis, automorphisms) | instrument `ks`, orders 22 to 24 | done, see below |
| 2 | Enumerate only the core (vectors in at least two bases); let SAT place the pendant bases | count cores against structures at orders 20 to 26 | dropped: constant factor only |
| 3 | Prune in stage 1: a partial structure that contains an unembeddable graph kills its whole subtree | count subtrees cut at orders 22 to 24 | works, about 10% saving |
| 4 | Kill sparse structures by a counting argument (few bases means many colourings to block with few possible extra edges) | bound from the census | tried: the obvious count kills nothing |
| 5 | Symmetric systems only: prescribe an automorphism of prime order and enumerate orbit-wise up to order 30 | orders 22 to 24 must agree with the symmetric part of the full run | works, see below |
| 6 | Degrees of freedom: an embedding has 2n-3, each orthogonality costs one.  Are non-colourable graphs always overconstrained? | statistics on the known candidates | observation only, see below |
| 7 | Look for a smaller system: time-boxed sampling of dense or symmetric structures at orders 27 to 30 | follows from 5 | open |
| 8 | Vertex-critical only: require that deleting any vector makes the graph colourable (fewer candidates, more structures dead) | add to SAT, orders 22 to 24 | dropped: 10% fewer solutions, no change in growth |
| 10 | Sparse structures: find which constraints make them impossible, a lemma that transfers to all orders, or better symmetry breaking and splitting | 8 disjoint triangles at order 24 (160 s) | no lemma; pinning one pendant vector gives 35x on the most symmetric ones |
| 11 | Scale embeddability: mine obstructions that kill many candidates at once, parameter-free cross-product propagation | open candidate sets of the symmetric search | in-loop oracle works for most; 64 graphs open, see below |
| 12 | Types (section on connectivity of the 22-vector paper): the set of colourings a part allows on a small boundary.  Eliminate pendant vectors by their type; connectivity lemmas for boundaries of 3 vertices; size accounting as in the 17 + 17 = 34 argument | recompute the type table exactly, extend to 3 boundary vertices | tables done; no pruning and no counting argument, see below |
| 13 | Richer skeleton: attach the first extra edge of each pendant vector during the canonical enumeration, so symmetry is removed exactly and subtree pruning by the library gets more edges to work with | 8 disjoint triangles at order 24 | dropped: slower in every variant |
| 14 | Forbid small unembeddable graphs up front: a clause for every placement that needs at most one or two extra edges | order 22 | solutions down 17x, solving time down 29%, listing the placements costs more than that |
| 9 | Certification: DRAT proofs per structure, independent check of the library | after the method settles | open |

Observations
------------

 * Order 26: the part that also handles the sparsest structures (fewer
   than 12 bases) ran for over 8 hours while the other 4799 parts took 4
   hours of wall-clock time together on 24 cores.  Sparse structures are
   few but expensive: ideas 2 and 4 aim at them.

Results so far
--------------

Census (orders 22 to 24):

 * Time is not where the count is.  At order 24, 74% of the structures have
   14 or 15 bases and take under 20% of the time.  Time is spread evenly
   over 8 to 14 bases: each sparser layer has 10x fewer structures that
   are each 10x more expensive.  The single structure of 8 disjoint
   triangles takes 12% of all time at order 24.
 * The growth in CPU comes from structures that have solutions which the
   library must kill one by one: 7.5%, 22% and 44% of the structures at
   orders 22, 23 and 24, taking 10%, 43% and 66% of the time.  The number of
   solutions grows 20x per order.  Adding a clause for every copy of the
   unembeddable graph halves the solutions but hardly the time.
 * Idea 2 (cores): the number of cores grows as fast as the number of
   structures (ratio flat near 130x for the strictest definition).
 * Idea 3 (prune partial structures containing a library graph): sound,
   25 patterns suffice, leaves 28% of the structures at order 26.  But the
   pruned ones are the cheap ones: about 10% of CPU saved.
 * Idea 4: bounding the number of colourings an extra edge can block and
   the number of extra edges (squarefree) kills no structure at all.
 * Idea 8 (vertex-critical): validated against brute force up to order 21,
   where it removes 70% of the solutions without library.  With the library
   it removes only 10% (11.5%, 10.4%, 9.6% at orders 22 to 24) and the eager
   encoding costs 1.6x CPU.  A lazy check is cost-neutral.  The slow sparse
   structures are unaffected.
 * Idea 6: every candidate of order 25 and 26 (non-colourable, no known
   unembeddable subgraph) has between 4 and 7 edges more than the 2n-3
   degrees of freedom of an embedding; the 33-vector system of Peres has 9
   more.  So a Kochen-Specker system is never a generic embedding, but
   this gives no pruning by itself: the library already contains the small
   overconstrained graphs.
 * Idea 5 (symmetric systems): orbit-wise generation for an automorphism
   of prime order p with F fixed vertices, validated against the full
   search up to order 22 (identical solution sets for p = 2, 3, 5, 7) and
   on the 33-vector system of Peres.  With the library and z3:
     - order 27: no Kochen-Specker graph with an automorphism of odd prime
       order, nor with an involution with at most 9 fixed vertices;
     - orders 28 and 29: none with an automorphism of odd prime order;
     - so, given the full search up to 26, a Kochen-Specker system with at
       most 27 vectors has no nontrivial geometric symmetry.
   Odd primes take seconds to minutes up to order 30.  The limit is not the
   enumeration but the library: candidates for p = 2 go 0, 4, 30, 301, 4514
   at orders 24 to 28, and (order 30, p = 3, no fixed vertex) leaves 2798.
   Open: p = 2 at orders 28 to 30, p = 3 and 5 at order 30.
 * Idea 10 (sparse structures).  Disjoint triangles cannot be completed up
   to 8 triangles (order 24), but 9 disjoint triangles (order 27) can, even
   with the library: from order 26 on sparse structures yield candidates
   and no combinatorial lemma can remove them.  Up to 7 triangles the
   contradiction only uses that two disjoint bases have at most one edge
   between them.  Assuming one pendant vector has the largest number of
   extra edges in its orbit, splitting on that number and putting it first
   in the lex-leader order takes 8 disjoint triangles at order 24 from 134 s
   to 3.5 s.  It only pays if the pendant orbit is about two thirds of the
   graph; otherwise it is a 2 to 4x loss.
 * Idea 12 (types).  Search with boundary vertices validated against brute
   force up to 10 vertices.  Lower bounds for orders above 14 rest partly
   on a numerical embeddability test, as z3 cannot decide many of the
   sparse graphs involved.
     - A vertex with fixed colour 1 needs at least 22 vertices by the
       library alone (the table in the paper says 17) and one with fixed
       colour 0 at least 15, so a cut vertex needs 15 + 22 - 1 = 36
       vertices: a minimal system is 2-vertex-connected.
     - The non-trivial 2-type {00, 10, 01} occurs on 8 vertices (graph6
       `GwCyS_`, last two vertices), not 10 as in the table of the paper.
     - "Two non-adjacent vertices have the same colour" needs exactly 17.
     - Boundaries of 3 vertices: small gadgets (4 to 11 vertices) already
       carry non-trivial types, so separators of size 3 give nothing for
       at most 30 vertices.
   Separators are not visible in the basis structure and candidates are
   highly connected anyway: no pruning of the main search, and the additive
   argument is defeated by the cheap gadgets.
 * Idea 14 (small unembeddable graphs up front; the 24 library graphs on
   10 to 12 vertices, placements with at most r extra edges), on 396,136
   structures of order 24 with at least 10 bases:

   | r | solutions | SAT calls | solving | listing placements |
   |---|----------:|----------:|--------:|-------------------:|
   | - |   679,985 |   939,711 |   245 s |                  - |
   | 1 |   183,963 |   339,617 |   217 s |              277 s |
   | 2 |    40,659 |   196,332 |   173 s |             1244 s |

   The solver hardly cares about the number of solutions: most of the time
   per structure is setting up and the first call (about 0.4 ms).  Not
   worth it unless the listing becomes nearly free, and then 30% at most.
 * Idea 11 (embeddability).  An oracle called from the search for every
   solution the library does not kill: it gives z3 only the violated
   conditions, one at a time, and the conditions used form a small
   unembeddable subgraph (median 0.4 s per call, against 200 s for greedy
   minimisation with z3).  Obstructions are mostly 15 to 17 vertices.
   The open classes of the symmetric search went from 14,922 to 867
   candidates (122 up to isomorphism), of which 64 are undecided: these
   need three free parameters and z3 does not get through.  The closures
   use 144 obstructions that the plain check could not confirm.
   Parameter-free cross-product propagation refutes none of the 6,991
   open candidates and only 7% of the library.
 * Idea 11, continued.  Singular (Groebner basis over Q, saturated by the
   non-parallel conditions) decides what z3 cannot: all 64 open graphs of
   the symmetric search and the one open candidate of order 26 are
   unembeddable, at most 7 s each, cross-checked with msolve.  62 of the
   64 have no embedding even over the complex numbers.  The choice of the
   starting triangle (smallest equations) matters most.  Of the 144
   unconfirmed obstructions 139 are confirmed, 5 remain open.  Caveat:
   both engines use the same new encoding of the equations.
 * Idea 13 (richer skeleton): three sound variants, validated on orders 19
   to 21, all slower or break-even and none with lower growth.  Fixing
   pendant edges before SAT shrinks the group the lex-leader can use and
   each leaf then costs as much as the whole structure; the library almost
   never fires on a sparse skeleton with one to three extra edges.  The
   35x of idea 10 came from the split on the degree, not from pinning.
 * Idea 3 measured end to end: 58% of the structures pruned at order 24
   saves 7% of CPU (ratios 1.08, 0.80, 0.93 at orders 22 to 24).
 * The structures with at most 11 bases are a third of all CPU at order 24.

Second round: threads from left field
-------------------------------------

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

Third round: outcomes of the paths above
----------------------------------------

Raw work in `~/ks-results/agents/p1` to `p7` and `signs`.

 * Path 1, parity labels: dropped.  The fraction of structures with a
   labelling mod 4 whose image can be non-colourable is flat: 33, 44, 45,
   41, 34% at orders 20 to 24 (sampled).  It removes every structure with
   at least n-8 bases and keeps 85 to 97% of the sparser ones.  35 to
   40 ms per structure for the filter; labelled stage 2 is 50 to 100 times
   slower than the plain one.  Mod 8 removes nothing more.
 * Path 4, Q(sqrt 2): a theorem, no use for the search.  The form
   x^2+y^2+z^2 is isotropic over Q_2(sqrt 2), so SO(3) acts on a 3-regular
   tree; unit rays are edges, orthonormal frames the three edges at a
   vertex, and a perfect matching of the tree colours all rays with square
   norm (so all unit rays of Q(sqrt 2)^3).  An explicit rule colours 10 of
   the 16 square classes.  Residues mod powers of sqrt 2 are never
   colourable (frames with three congruent rays exist at every level).
   Peres: 21 unit rays on the edges within distance 3 of a vertex, 12
   rays of norm class 3 on its neighbours.  Non-colourable sets without
   class 3 exist.  Open: must a system over Q(sqrt 2) contain a unit ray?
 * Path 2, signs: positive.  Of the 1038 library graphs only 59 are
   unembeddable over C; 978 have complex but no real solutions, typically
   one equation whose remaining factor is positive (x^2+2 and the like).
   Sign test: unknowns sign<u,v> and sign det(u,v,w); main rule, for p
   orthogonal to a, b and q orthogonal to c, d: <p,q>[abp][cdq] is a
   positive multiple of <a,c><b,d> - <a,d><b,c>.  Unsatisfiable means
   unembeddable.  Refutes 998 of 1038 library graphs, 840 of the 933 of
   `graphs/min-unemb-fd3.g6`, all 16 candidates of order 26 that survive
   the linear program, 63 of the 64 graphs only Singular decided; none of
   371 embeddable controls.  Python and CaDiCaL: 0.4 s at 14 vertices, 4
   to 28 s at orders 26 to 30.  Four graphs of `min-unemb-fd3.g6` minus
   an edge are still unembeddable (confirmed by z3 and Singular).
   Follow-up running: the test inside the SAT problem of stage 2.
 * Path 3, other skeletons: dropped.  Lines first (the k vertices of
   largest degree with their neighbourhoods and matchings): few skeletons
   (k=2: 764 to 2921 at orders 17 to 24, 1.2x per order) but 300 to 1500
   times slower than triangles first at orders 17 to 19 and growing 5 to
   10x per order; validated against `ks -a` at orders 17 to 19 only.
   Graphs with few triangles do not have longer lines.  With the triangles
   unknown, non-colourability needs tens of thousands of long learned
   clauses.  Embeddability first: library-free squarefree graphs with
   every vertex in a triangle number 25, 67, 244, 1141, 6056, 42431,
   352491 at 10 to 16 vertices; the library removes 4 to 28% of them.
   Triangle structure plus a longest line: no change.
 * Path 5, fields: the hypothesis "dense rigid graphs live over Q or
   Q(sqrt 2)" is refuted.  Rigid embeddable squarefree graphs on at most
   30 vertices with excess m-(2n-3) of 4 to 15 exist over Q(sqrt 3),
   Q(sqrt 5) (30 of the icosahedral axes: 72 edges), Q(sqrt 6) and a cubic
   field; flexible ones with excess up to 6.  Exhaustively (squarefree,
   connected, minimum degree 3) the largest excess of an embeddable graph
   is 0 up to 12 vertices, 1 at 13 to 15, 2 at 16 and 17, and the share
   over Q rises with the excess.  The field of coordinates in the frame of
   a base depends on the base (Conway-Kochen: Q, Q(sqrt 2), Q(sqrt 5),
   Q(sqrt 2, sqrt 3)); the invariant is the field generated by the
   normalised Gram matrix plus a quaternion obstruction.  Conway-Kochen
   has exactly one embedding up to rotation, Peres two (conjugate).
   Candidates of order 25 are far from embeddable: no deletion of one
   edge (1616), and none of 620 sampled deletions of two, is embeddable.
   Not contradicted: a rigid graph with excess at least 4 that is
   realisable over Q_2 is rational (small sample).
 * Signs inside the search (follow-up to path 2).  Fast test in C++:
   rules L and N suffice (986 of 1038 library graphs), with gauge fixing
   (the first nonzero inner product of each vertex is positive) and lazy
   instantiation: 5 ms at 14 vertices, 50 to 100 ms at orders 25 to 30.
   Refutes all 31 candidates of order 25, all 1067 of order 26, 63 of the
   64 hard symmetric graphs, 4186 of 4193 and 2769 of 2798 of the open
   symmetric sets; none of 1259 embeddable controls; 109 of 109 sampled
   DRAT proofs check.  Gauge fixing is argued by hand and lightly tested.
   Sign variables in the SAT problem of stage 2: 1.3 and 2.3 times the
   baseline at orders 21 and 22, dropped.  Sign test as a generator of
   obstructions (failed core becomes a pattern): baseline cost and no
   candidates at orders 21 to 23 and on parts of 24 WITHOUT the library
   of Li and Ganesh, with 47 learned patterns (19 confirmed by z3).
   Growth per order unchanged.  Bare structures: refuted only when dense
   (never with 10 or fewer bases).  8 disjoint triangles: no model ever,
   so nothing to test.
 * Path 6, number of bases: at least 10, by hand plus two certified
   constants (not reviewed, literature not checked).  Every ray may be
   assumed in a base.  An edge outside the bases joins two disjoint
   bases, and two disjoint bases carry at most one such edge.  Rule for a
   direction u and 1/3 <= t < 1/2: colour v with 1 iff <u,v>^2 > t and v
   is the largest in every base through it.  It fails only if a base has
   all three values at most t (probability z = 3c - 2 + 3q, c = sqrt t),
   or an edge outside the bases has both ends above t (q), or a ray in
   k >= 2 bases is beaten by a base-mate above t (q/2 each, 2k of them).
   So T z(t) + (E' + S) q(t) >= 1, S the sum of k over rays in at least
   two bases.  For T <= 9, E' + S <= 36 + 13 and 9 z + 49 q < 0.974 at
   t = 607/1250.  Lower bounds on E' + S: 39, 31, 27, 24, 22 for T = 10
   to 14.  Exactly 10 bases: no completion at all on up to 25 vectors;
   none embeddable on 26, 27; four structures open on 28 to 30.  As a
   cardinality constraint it closes the 10-base structures of order 24 in
   7 s (187 s before).  Order 26 then needs only its 341 structures with
   11 bases (run started; logs in `~/ks-results/order26/m11`).
 * Path 7, connectivity: a minimal Kochen-Specker graph on at most 29
   vertices is 3-vertex-connected.  On 30 vertices one case is open: a
   non-adjacent separator {u,v} with the 8-vertex "not both 1" gadget
   (`GwCyS_`) on one side and on the other 24 vertices with u and v both
   of fixed colour 1.  Two non-adjacent vertices both of fixed colour 1
   need at least 24 vertices (orders up to 23 run: 443,001 structures and
   6.3 CPU-hours at 23, no candidate; order 24 would take about 60
   CPU-hours).  A vertex of fixed colour 1 needs at least 23: the 17
   candidates at order 22 are refuted by the sign test, by linear
   certificates and by z3 or Singular.  No numerical embeddability test
   is used any more.  Relies on `types/kst.cpp` (unreviewed), the library
   of Li and Ganesh and the 7,257 obstructions of the order-29 run.  No
   use for pruning.  Raw work in `~/ks-results/agents/p7`.
 * Order 26 closed (the inequality it uses was later proved in Lean, `lean-ten-bases/`).  The 341 structures with 11 bases:
   about 3 hours on 8 cores, 2 candidates, both unembeddable.  With the 2264
   structures with 12 or more bases of the unfinished part (no
   candidate), the 18 with 10 bases (constraint E' + S >= 39) and the one
   with 9 (excluded), the counts add up to 61,790,826.  The patch with
   the constraint is `experiments/bases-constraint.diff`, the certified
   constants `experiments/ten-bases-cert.py`.

Fourth round (19 December)
--------------------------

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

Fifth round (19 December): more threads from left field
-------------------------------------------------------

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

Sixth round (20 December): raising the bound on the number of bases
-------------------------------------------------------------------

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
 * Covering, not area (~/ks-results/agents/cover2, NOTES.txt).  Nothing
   proved for T = 10..12.  Numerical: at t = 1/2 there are no join
   events, so T copies of K = {max x_i <= 1/2} must cover the projective
   plane.  Best found: 10, 11, 12 copies leave 8.0%, 3.7%, 2.8%
   uncovered; 13 cover exactly (13 of the Peres bases).  So cov(K) = 13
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

Seventh round (21 December): reassessment
-----------------------------------------

 * Forbidden local configurations (agent reducible, NOTES.txt in
   ~/ks-results/agents/reducible).  Lemma: if a triangle {v,a,b} of a
   vertex-minimal system has two vertices v, a of degree 3 with outside
   neighbours w, y, then without v and a every colouring has w = y = 1,
   b = 0.  Two non-adjacent vertices of fixed colour 1 need at least 25
   vertices (path 7), so no triangle has two vertices of degree 3 when
   n <= 26 (hand proof, plus the uncertified searches of path 7).  As
   clauses: removes 5 to 20% of the models at orders 21 to 27, no change
   in CPU (0.92 to 1.05).  Violated by 13 of 31, 251 of 1067 and 226 of
   497 candidates of orders 25, 26, 27.  Not true in general: a 34-ray
   integer system has such a triangle.  For n = 27 to 30 it needs the
   forced-colour search at orders 25 to 28 (estimated 40 to 300,000
   CPU-hours).  Other small configurations tested all have realisations
   with at most 33 rays: nothing further to exclude cheaply.
 * Correction: the "precheck" counter of ks.cpp counts structures in which
   some colouring cannot be blocked by any allowed edge, not structures
   killed by the library (that is "libdead").

 * Fresh look at everything (agent fresh, ~/ks-results/agents/fresh,
   NOTES.txt).  No idea that changes the growth.  Found:
     - Numbering rays in many bases first (the order of symsparse) also
       helps the dense bulk: 645 s -> 555 s on 9 random order-27 parts
       (0.94 to 1.43x per part), 1.9x on one other part, 2.1x on 8 sparse
       structures, 2.7x there with cubes.  Same 2,495 classes at order
       21.  Not yet combined with the sign patterns of signsearch.
     - A 25-ray integer set (54 edges, 14 bases) with one ray of fixed
       colour 1, verified exactly; so that minimum is 23, 24 or 25.
     - Splitting off a base that shares no ray: fails as a lemma (the
       gadget exists with about 21 rays, heuristic) and as a search.
     - Theorems minus one edge: Petersen in none of 1,610 candidates, the
       two 14-vertex ones in 141.  Untested as a pruning rule.
     - Five sparse graphs (18 rays, 30 edges; 19 rays) pass library and
       sign test but do not embed numerically; undecided by z3, Singular.
     - Literature (web pages, not full papers): arXiv:2610.27523 claims
       the double-cap conjecture (density 1 - 1/sqrt 2), which would
       prove optimality of the round cap; arXiv:2604.19947: the smallest
       KS set containing the 25-ray completion of Yu-Oh has 33 rays.

 * Soundness audit (agent audit, ~/ks-results/agents/audit, NOTES.txt):
   no bug that wrongly excludes a case at orders 25 and 26.  Library: no
   graph of the 7,257 lies in any of 23 large embeddable sets; 5,912 are
   refuted by two independent sign tests, the other 1,345 by Singular
   and/or z3 (one line rests on z3 plus an earlier Singular run).
   ks.cpp read line by line; Conway-Kochen 31 is found through -f with
   the full library; complete solution sets agree with a geng-based
   generator at orders 10 to 15 (357 comparisons); own stage 2 agrees on
   about 2,600 structures of orders 25 to 27.  Independent enumerator
   confirms 9,897,405 and 61,790,826 structures.  The order-27 graph
   that passes the sign test has no embedding even over C (two Singular
   encodings).  Remarks: part.sh does not test hard=0 (it was 0
   everywhere); the abandoned order-26 part printed 10 candidates, not 6
   (1,075 in total, all refuted); 7,178 distinct library graphs.
   ksr -D (every pendant ray has two outside neighbours) is not implied
   by minimality; for ten disjoint bases it follows from the certified
   greedy constants (9 x 0.100304 + 0.060676 < 1).
   Still trusted: nauty, CaDiCaL, no SAT proofs.  Order-25 stage 2 not
   rerun by the audit; full rerun started (~/ks-results/order25/rerun).

 * Dense bulk (agent bulk, ~/ks-results/agents/bulk, NOTES.txt; program
   kbH.cpp, mini.h, trie.h).  Stage 2 is 5.2, 7.6, 5.5, 6.2x faster at
   orders 24 to 27 on random parts (4.0, 5.7, 3.8, 5.1x with the
   generator); growth about 16x per order against 18x, within sampling
   error.  A small dedicated CDCL solver (4-cycles and triangles on
   bitmasks, bit-sliced colouring clauses, a library hit is a conflict),
   20 library patterns matched on partial assignments (5 hardly help, 90
   cost too much), the same patterns pruning the generator, lex-leader by
   degree.  Old program: 82% of the time at order 27 is in SAT calls after
   the first; T = 14 to 16 take 84% of it.  Only 1.7x on a slow sparse
   structure.  Validated: model counts without library at orders 19 to
   22, complete orders 22 and 23, a few parts of 26 and 27 (one part
   lists 185 candidates against 145: all 145 are among them, the rest are
   supergraphs, the full count is 185 with both).  Not reviewed.
   Order 28: 850 +- 190 CPU-hours for the bulk, sparse tail unknown,
   perhaps 1,100 more (14 of 15 sampled parts of 60,000 finished).

Eighth round (22 December): tolerance instead of residues
---------------------------------------------------------

Suggested by a colleague: the real analogue of the tower mod 4, 8, 16.
Call a set of rays eps-uncolourable when the graph of the pairs with
|<u, v>| <= eps has no 010-colouring, and let b(eps) be the smallest
size of such a set.  A Kochen-Specker system is eps-uncolourable for
every eps, so b(eps) is a lower bound, and by compactness it equals the
true minimum for all eps below some positive threshold.  Scripts in
`experiments/tolerance/`, runs in `~/ks-results/agents/tolerance`
(NOTES.txt).  Main session, about an hour; numerical; not reviewed.

 * For a graph G let eps(G) be the least tolerance at which it can be
   drawn: the minimum over unit vectors of the largest |<u_a, u_b>| on
   an edge (`eps.py`: L-BFGS on a p-norm, then SLSQP, 12 to 40 starts;
   upper estimates, about a second per graph).  Then b(eps) <= n as soon
   as some uncolourable G on n vertices has eps(G) <= eps.
 * The candidates of the search are 4 degrees or more from real:
   eps(G) is 0.076 to 0.122 on the 31 of order 25, 0.066 to 0.159 on 535
   of order 26 (median 0.104), 0.072 to 0.138 on 338 of order 27 (the
   runs were stopped there).  The witnesses of the residue tower are
   further off: 0.161 to 0.190 (17 classes mod 4), 0.134 and up (22 mod
   8), 0.122 and up (24 to 26 mod 16).
 * But the small eps-uncolourable sets are of another kind.  All
   edge-critical uncolourable graphs on up to 11 vertices (1, 1, 5, 21,
   133, 1087 on 4, 7, 8, 9, 10, 11 vertices; K4-free only at 11;
   `crit.cpp` on geng): the least eps(G) is 1/3 for 4 to 6 rays, 0.2172
   for 7 to 9, 0.1604 for 10 and 11.  The optima are circulants.
 * **Cone family** (`cone.py`).  Take n rays equally spaced on a cone
   around an axis, n not divisible by 3, k = floor(n/3), and join i to
   i +- k and i +- (k+1).  The triangles {i, i+k, i+2k+1} cover every ray
   three times, so a colouring would have n/3 rays of colour 1: there is
   none.  With c1 = cos(2 pi k/n), c2 = cos(2 pi (k+1)/n) and the cone
   chosen so that the two inner products are +eps and -eps,

       eps(n) = (c1 - c2) / (2 - c1 - c2),   n eps(n) -> pi/sqrt 3 = 1.81.

   n = 4 is K4.  eps(n) = 0.1269, 0.1050, 0.0895, 0.0780, 0.0691,
   0.0620, 0.0563 for n = 13, 16, 19, 22, 25, 28, 31.  It is the frame
   rotating about (1,1,1): a continuous obstruction that has nothing to
   do with Kochen-Specker systems, and it caps b(eps) at about 1.74/eps.
 * Consequence: b(eps) <= 26 for eps >= 0.0657 (a candidate of order 26)
   and <= 28 for eps >= 0.0620, so a bound of 27 or 28 by tolerance
   needs eps < 0.066, and 29 needs eps < 0.062.  The finite version (map
   each ray to the nearest point of a net of covering radius eta; exactly
   orthogonal rays land within sin 2 eta) then needs a net of more than
   2,200 points of degree about 150, against 448 classes for mod 16,
   which gave 24; a net of 448 points cannot give more than 13.  The
   graph-first version is the exact search with a weaker library (4-cycles
   are no longer forbidden), so it costs more than the exact search and
   proves less.  **Not practical as a route to the bound.**
 * What it does give: the staircase b(eps) itself, a statement about
   Kochen-Specker sets at finite precision.  Known now: b = 4 down to
   1/3, 7 down to 0.2172, 10 down to 0.1604 (numerical, by the
   enumeration), then upper bounds only.  Open: whether the cone family
   is optimal between 13 rays and the point where near-misses of real
   systems take over (0.063 at 26 rays against 0.069 for the cone).
 * The first step is a theorem up to the enumeration: four unit vectors
   with all |<u, v>| <= t < 1/3 have a Gram matrix with least eigenvalue
   at least 1 - 3t > 0, so they are independent, which is impossible in
   R^3; hence K4 needs 1/3, and there is no K4-free uncolourable graph
   on 4, 5 or 6 vertices (`crit.cpp`).  So b(eps) = 4 for eps >= 1/3
   and b(eps) >= 7 below.  The values 0.2172 and 0.1604 are optimiser
   estimates (the rank condition is not convex, so no easy certificate).
 * Later runs (23 December).  All candidates: the least eps(G) is 0.0633
   over the 1,071 of order 26 and 0.0421 (2.4 degrees) over the 506 of
   order 27, so the figures above are superseded: b(eps) <= 27 for
   eps >= 0.0421, and a bound of 28 by tolerance needs eps < 0.042.  A
   sample of the symmetric candidates: least 0.0516 on 310 graphs with 28
   vertices; on 355 with 30 vertices the least is 0.0073 (0.4 degrees;
   stable over 150 starts; graph 57 of `data/symmetric/open_all.g6`,
   refuted by Singular), the next 0.0225, the median 0.135.  So the last
   steps of the staircase lie below 0.01.
 * Twelve rays: all 11,321 edge-critical uncolourable K4-free graphs on
   12 vertices (geng, 256 parts) have eps(G) >= 0.1604 (12 starts each;
   11 reach that value).  So, numerically, b(eps) = 10 for
   0.1604 <= eps < 0.2172 and b(eps) >= 13 below 0.1604: the cone family
   is optimal up to 12 rays.  The 13-ray cone (0.1269) is the next step
   it predicts; untested.
 * Literature (three web searches and two papers read by a subagent,
   not a proper search): nothing found that defines b(eps) or has the
   cone family.  Closest: Liu and Ramanathan, arXiv:2412.20126
   ("eps-orthogonality graphs": odd cycles with nearly orthogonal
   neighbours, for randomness from a single qubit; probabilistic models,
   no 0/1 colouring, no count of vectors); Mermin, quant-ph/9912081, and
   Appleby and Cabello in the finite-precision debate after Meyer, Kent
   and Clifton argue by continuity without any finite set.

Ninth round (22 December): neighbourhood of the known systems, gadgets
----------------------------------------------------------------------

Two agents, both finished; not reviewed.

 * Local minimality (agent swap, ~/ks-results/agents/swap, NOTES.txt;
   sources in `experiments/local-minimality/`).  C = Conway-Kochen 31,
   U = C with all cross products of two of its rays (147 rays).  A ray
   outside U is *wild*: it is orthogonal to at most one ray of C.  SAT
   over the choice of rays, geometry of the wild rays learned lazily or
   enumerated exactly up to signature.
     - Any number of new rays: a system with at most 30 rays has at
       least 4 wild rays (W = 0, 1, 2, 3 all refuted).
     - A system with at most 30 rays has at least 7 rays outside C, so
       it shares at most 23 with any rotated copy: removing k <= 7 rays
       of C cannot be repaired with k - 1 new ones.  (Copy means the
       coordinates, not a different embedding of a part of the graph.)
     - C is the only system with at most 31 rays inside U.
     - Peres 33 (U has 217 rays): a system with at most 32 rays has at
       least 4 wild rays and at least 6 new ones.  Six new rays with
       exactly 5 wild is the one case missing for 7 (`q13.sh`).
     - Validation: Conway-Kochen is found again after deleting 2, 3,
       4, 5 and 8 of its rays, also when some of them are wild for the
       rest.  The completeness of the lists of wild groups is a hand
       argument, unchecked; no SAT proofs.
   This is about all rotations of C at once: a system may be placed in
   any way relative to C.  It says nothing about systems far from C.
 * The 8-vertex 01-gadget as a case split (agent unavoid,
   ~/ks-results/agents/unavoid, NOTES.txt).  No speed-up; dropped.
     - The gadget (two non-adjacent vertices that cannot both be 1) is in
       every completion of the search at orders 17 to 22 (computed) and
       in all but 7 of about 1,600 candidates: missing in 0 of 31, 4 of
       1073, 2 of 506 at orders 25, 26, 27, and in one non-embeddable
       graph of order 23.  With one gadget on 11 vertices added it is
       unavoidable up to order 23, and one of the two occurs in every
       candidate.  Only "some gadget" is forced in general (short hand
       proof, unchecked).
     - Minimal gadgets up to 11 vertices: one on 8, none on 9 and 10, two
       on 11 without the first.
     - CPU, plain against split: 4.5 against 15 to 20 s; 119 against
       over 152 s; 143 against over 222 s (the last two stopped
       unfinished).  Loaded machine, single runs; the slowest structures
       were not tried.  The case without the gadget takes 4 to 7% of the
       plain time, but nearly all completions contain the gadget, so the
       other case is as hard as before.

Tenth round (22 December): following the error to a smaller system
------------------------------------------------------------------

Main session, about two hours on 3 to 4 cores; numerical, not reviewed.
Sources and logs in ~/ks-results/agents/nearmiss (NOTES.txt).

 * The remaining tolerance runs of the eighth round finished.  Least
   eps(G): 0.0421 among the first 506 order-27 candidates, 0.0633 at
   order 26, 0.0516 and 0.0073 among 665 symmetric candidates on 28 and
   30 vertices, 0.1604 over the 11,321 edge-critical graphs on 12
   vertices.  So b(eps) <= 27 for eps >= 0.0421 and <= 30 for eps >=
   0.0073, below the cone family.
 * The graph with 0.0073 (30 vertices, 66 edges) is a real near miss: 32
   starts give the same value, smallest angle between rays 19 degrees,
   all 66 edges off by the same 0.42 degrees.
 * Local search (`nm.cpp`): state = an edge-critical uncolourable graph
   with its best drawing, energy = root of the sum of squared inner
   products over the edges.  Move: remove up to 5 rays, add cross
   products until uncolourable, make critical, minimise.  Energy 0 would
   be a Kochen-Specker set, also when rays merge (collapse lemma).
     - Calibration: Conway-Kochen is rebuilt after removing 4 or 10 rays
       (1 minute each), not after 14 or 18 (4.5 minutes each).
     - Blind at 31, from unrelated graphs: energy 0.034, and a set with
       26 rays in common with Conway-Kochen, but never 0.
     - At 30: least energy 0.0387, a set with 26 rays of Conway-Kochen;
       many sets at 0.044 to 0.050 with 13 to 17 in common (10 for the
       0.0073 graph, whose energy is 0.049).
     - Moves that first remove rays until the rest is exact (`nm2.cpp`)
       got no further in four rounds of 4 minutes.
   Since the blind run misses the known zero at 31, finding none at 30 is
   weak evidence only.

 * One cell per piece and Euler's formula (agent fejes, 22 December;
   ~/ks-results/agents/fejes, NOTES.txt; `writeup/cells.md`,
   `experiments/free-pieces/`).  Gives at most 10 bases; nothing proved.
     - At t = 1/2 a base leaves 8 cusped pieces of 0.19057 sr; T bases
       need an average cell below 82.4, 74.9, 68.7, 63.4% of a piece for
       T = 10, 11, 12, 13.
     - Largest geodesic polygon in a piece (exact, Gauss-Bonnet; Monte
       Carlo agrees): 76.9, 89.9, 94.3, 96.4% for 3, 6, 9, 12 sides.
       With 6 sides on average: 73.4 pieces, T >= 10.
     - Not valid as stated: a cell must follow its piece's concave side
       where the piece covers alone, and with curved sides a cell with 3
       neighbours can be the whole piece (hand argument).
     - Free pieces (numerical, 400,000 grid points): 72, 76, 80, 84, 86,
       88 leave 6.8, 4.2, 2.0, 0.48, 0.23, 0.03% uncovered; 92 cover the
       grid, margin 0.02 degrees, not certified.  Ten whole bases leave
       8%.  So single-piece arguments cannot give 12 bases; 11 has about
       2% to spare, which the optimiser may not resolve.
     - A 4,000-point grid is covered by 80 pieces: artefact, the spikes
       pass between the points.

Review of the bulk solver (22 to 23 December)
---------------------------------------------

A second agent, told to assume a soundness bug in `kbH.cpp`, `mini.h` and
`trie.h` and to find it (~/ks-results/agents/solver-review, NOTES.txt).
None found, by reading or by test; no proof logs, so evidence only.

 * Faults found, all ending in a crash or an ignored option: clause
   offsets overflow at 2^31 entries (days on one structure, by
   extrapolation); -Q 20 with a library of under 20 graphs reads out of
   bounds; -c and -G without -Q are ignored.  `guards.patch` there makes
   all four stop with a message; applied to the copy in this repository.
 * Order 24 complete: 1,748,733 structures, old and new agree part by part
   without -Q -G; with them 834,992 structures remain, no candidates.
 * Small or no library, orders 16 to 25 and 28: model sets identical to
   CaDiCaL, about 746,000 models.
 * Order 27: all 327 candidate classes of 26 parts found again; all 506
   candidates found when 10 to 30% of the variables are fixed to them.
 * Seven planted bugs all caught.  One in the shared symmetry code shows
   only against the old program, not against `kbH -M 0`.
 * Open: of the 49 structures of order 28 with 10 or 11 bases, 47 take more
   than 6 seconds; hardly any was run to the end.

Order 27 finished on 23 December at 15:37 (state in writeup/README.md).
The new solver against the old on the last structures: 0.18571 1.5 h
against 28 h, 0.18574 3.4 against 28.5, 0.18563 4.6 against 30.5; 0.18582
1.0 and 0.18580 5.6, the old program unfinished after 24 and 27 hours.
