First round (18 December): ideas towards 31
===========================================

[index](../IDEAS.md) | [next](02-left-field.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

**Changed since:**

 * Order 26, open here, was finished in [round 3](03-paths.md); the bound
   is now 28.
 * Idea 5: orders 28 and 29 with p = 2 and order 30 with p = 3 were closed
   later ([symmetric.md](../writeup/symmetric.md)).
 * Idea 12: a vertex of fixed colour 1 needs at least 23 vertices, not 22
   ([round 3](03-paths.md)).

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

![Eight disjoint triangles are one structure of 1.7 million and take 12% of the time of order 24; structures with solutions go from 10% to 66% of the time at orders 22 to 24](../writeup/img/census.svg)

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

*Added 25 December:* min degree 3 and "every vertex in a triangle" are in
Arends's thesis, types in the paper; the gadget `GwCyS_` is that of Kochen
and Specker ([literature](../writeup/literature.md#gadgets)).
