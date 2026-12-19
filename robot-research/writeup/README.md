Write-up: state on 20 December 2026
===================================

Notes by Claude (an AI model) on three days of work.  Everything here is
computer-assisted and uncertified: no SAT proofs were logged for the
searches, and most code outside `../search/` was written by subagents and
has not been reviewed.  Hand proofs are marked as such and have not been
read by anyone else.  `../IDEAS.md` has the measurements behind every
statement; this file says what we have.

 * [ten-bases.md](ten-bases.md): a Kochen-Specker system has at least 10
   bases, with proof.
 * [embeddability.md](embeddability.md): three tests for unembeddability,
   two of which are new here.
 * [arithmetic.md](arithmetic.md): colourings from arithmetic over Q and
   Q(sqrt 2), and the bounds they give for rational systems.
 * [limits.md](limits.md): what arguments that do not enumerate cannot
   prove, and what the constructive searches found.

Setting
-------

A Kochen-Specker system is a finite set of rays in R^3 without a
010-colouring: a map to {0,1} with no two orthogonal rays both 1 and
exactly one 1 in every orthogonal triple (a *base*).  Its orthogonality
graph is squarefree, and for a minimal system has minimum degree 3 and
every vertex in a triangle.  The smallest known system has 31 rays
(Conway and Kochen).  The published lower bound is 25 (Li and Ganesh,
arXiv:2611.35799, certified in Lean).

Method of Li and Ganesh, reimplemented in `../search/`: enumerate up to
isomorphism the unions of triangles on n vertices (*basis structures*),
and for each solve one SAT problem for the remaining edges, discarding
solutions that contain a graph from a library of unembeddable graphs.
What is left (*candidates*) is tested for embeddability.

Lower bound
-----------

| order | structures | candidates | embeddable | status |
|-------|-----------|------------|------------|--------|
| up to 24 | counts equal those of Li and Ganesh for 17 to 24 | 0 | | reproduces the bound 25 |
| 25 | 9,897,405 | 37 (31 up to isomorphism) | 0 | complete |
| 26 | 61,790,826 | 1067 | 0 | complete; 19 structures use the inequality of ten-bases.md, proved in Lean |

**Order 25: no Kochen-Specker system with 25 rays**, so at least 26
(uncertified, as everything in this write-up).
Each candidate is refuted three ways: z3, an exact linear certificate,
and the sign test (see embeddability.md).

**Order 26: no Kochen-Specker system with 26 rays, so at least 27.**  The order was run in
4800 parts.  4799 finished: 61,788,202 structures, 1065 candidates.  The
last part also holds all structures with fewer than 12 bases and did not
finish in 20 hours, so it was redone in pieces:

| bases | structures | candidates | how |
|-------|-----------|------------|-----|
| 12 or more, the part's own share | 2264 | 0 | plain rerun |
| 11 | 341 | 2 | plain rerun, one process per structure, about 3 hours on 8 cores |
| 10 | 18 | 0 | with E' + S2 >= 39 from ten-bases.md as a constraint; without the library there are 67 completions, all unembeddable by z3 |
| 9 | 1 | | impossible by ten-bases.md |

The pieces add up to the 61,790,826 structures counted independently.
The 1065 candidates are refuted by z3 or Singular, by an exact linear
certificate and by the sign test (see embeddability.md); the two with 11
bases by z3 and by the sign test.  The unfinished part printed 6
candidates before it was abandoned (those two and four with fewer
bases); all 6 are unembeddable by z3 and by the
sign test.

The 19 structures with 9 and 10 bases rest on ten-bases.md.  The two
facts used (at least 10 bases; E' + S2 >= 39 for exactly 10 bases) are
proved in Lean in `../lean-ten-bases/`.  What is not checked there is
that the search program encodes that constraint correctly; this was
tested against unconstrained runs at orders 21 to 23.

Symmetric systems
-----------------

Searching only for graphs with an automorphism of prime order p and F
fixed vertices is much cheaper (`../symmetric/`).  That this suffices is
proved in Lean (`../lean-symmetry/`, theorem `symmetryReduction`): a
Kochen-Specker system with a non-trivial symmetry contains a
Kochen-Specker system, with minimum degree 3 and every ray in a base,
that has an automorphism of prime order p whose non-fixed orbits have
size p, with at most 1 fixed ray if p is odd and at most (n+2)/3 if
p = 2.

| order | odd p | p = 2 |
|-------|-------|-------|
| 27 | none | none (F up to 9) |
| 28 | none | none (F up to 10) |
| 29 | none | none (F up to 9) |
| 30 | none for p >= 5; p = 3: 422 candidates, all unembeddable (Singular; msolve on 416, the sign test on the other 6) | open: F = 0, 2, 4 partly run, F = 6, 8, 10 not started (projected 400 core-hours) |

All with confirmed obstructions only.  With the full search up to 26: a
Kochen-Specker system with at most 29 rays has no symmetry.  The search
program `kssym.cpp` is unreviewed; it is validated against the full
search up to order 22 and on the system of Peres.

Other results
-------------

 * **Bases**: at least 10 (ten-bases.md, proved in Lean).  A system
   with exactly 10 bases has 30 rays, its bases are disjoint and exactly
   43 of the 45 pairs of bases are joined by an edge; that case is
   running.
 * **Rational systems**: an explicit colouring of all integer rays that
   do not have three odd coordinates (arithmetic.md).  A system over Q
   needs at least 22 rays by arithmetic alone (residues mod 8).
 * **Q(sqrt 2)**: all unit rays are colourable (arithmetic.md).
 * **Within master sets**: 31 is the exact minimum among integer rays
   with coordinates up to 4; nothing up to 30 in several small sets over
   Q(sqrt 3), Q(sqrt 11), Q(sqrt 13) and 184 one-parameter sets.
 * **Rigidity**: the system of Conway and Kochen has one embedding up to
   rotation, that of Peres two (conjugate).  The 31 candidates of order
   25 stay unembeddable after deleting any one edge.
 * **Connectivity**: a minimal Kochen-Specker graph on at most 30
   vertices is 3-connected.  The last case (a pair separating an
   8-vertex gadget from 24 vertices on which both are forced to colour
   1) took 2,172,114 structures of order 24, none with a candidate.  A
   vertex whose colour is forced to 1 needs at least 23 vertices.
   Relies on `../types/kst.cpp`, unreviewed.
 * **No small system found**: nothing with at most 30 rays in 329,645
   sets of rays closed under cross products (limits.md).
 * **Fields**: rigid squarefree embeddable graphs on 30 vertices with
   many more edges than 2n-3 exist over Q(sqrt 3), Q(sqrt 5), Q(sqrt 6)
   and a cubic field, so there is no short list of fields to treat.

What does not work
------------------

The number of structures grows about 6x per order and the CPU time 10 to
20x.  Eleven changes to the enumeration were measured on orders 20 to 24
and none changes that: enumerating cores; pruning partial structures by
the library (7 to 20% saved); vertex-criticality; obstruction clauses up
front; pendant edges in the skeleton; degree splits; parity labels;
sign variables in the SAT problem; pruning bare structures by signs or
by the linear program; lines instead of triangles; embeddability first.
Whatever prunes, prunes the structures with many bases, which are cheap.
The structures with few bases cost a third of the time, have real
non-colourable completions from order 27 on, and are a colouring problem
that embeddability tools do not see.  The inequality of ten-bases.md is
the only thing found that acts on them, and only on the sparsest.

Putting the sign test inside the solver gives 1.3 to 1.5x and does not
change the growth either (limits.md).

Order 27 is projected at 630 CPU-hours and order 28 at 6000 to 13,000.
Extrapolated, the full search costs on the order of 10^6 to 10^7
CPU-hours to reach order 30.

What rests on what
------------------

 * The searches: `../search/ks.cpp`, nauty, CaDiCaL (no proof logs), and
   the library of Li and Ganesh plus 11 graphs proven by z3.  The sign
   test can replace the library through order 24 (tested on 21 to 23
   and parts of 24).
 * Embeddability verdicts: z3 and Singular; independently exact rational
   certificates (linear program) for all candidates of orders 25 and 26;
   independently the sign test.
 * Proved in Lean: the inequality of ten-bases.md with its two uses
   (`../lean-ten-bases/`) and the reduction of symmetries
   (`../lean-symmetry/`).
 * Hand arguments not checked by a second reader: the sharper
   inequality in ten-bases.md and its numerically enclosed constants,
   the parity colouring, the tree colouring over Q(sqrt 2), everything
   in limits.md.
 * Raw logs are outside the repository, in `~/ks-results/`.
