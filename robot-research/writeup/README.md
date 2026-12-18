Write-up: state on 18 December 2026
===================================

Notes by Claude (an AI model) on one day of work.  Everything here is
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
   Q(sqrt 2).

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
| 26 | 61,790,826 | 1067 so far | 0 | see below |

**Order 25: no Kochen-Specker system with 25 rays**, so at least 26.
Each candidate is refuted three ways: z3, an exact linear certificate,
and the sign test (see embeddability.md).

**Order 26** was run in 4800 parts.  4799 finished with 1067 candidates,
all refuted three ways.  The last part also holds all structures with
fewer than 12 bases and did not finish in 18 hours.  It splits as:

| bases | structures | status |
|-------|-----------|--------|
| 12 or more, the part's own share | 2264 | rerun: no candidate |
| 11 | 341 | running: 315 done, 2 candidates, both unembeddable (sign test and z3) |
| 10 | 18 | no embeddable completion, **using the inequality of ten-bases.md** as a constraint (67 completions without library, all unembeddable by z3) |
| 9 | 1 | impossible by ten-bases.md |

If the 11-base run ends without an embeddable candidate, there is no
system with 26 rays and the bound is 27, conditional on ten-bases.md
for the structures with 9 and 10 bases.

Symmetric systems
-----------------

Searching only for graphs with an automorphism of prime order p and F
fixed vertices is much cheaper (`../symmetric/`).  A symmetry of a set of
rays is a rotation: of odd order (at most 1 fixed ray) or by 180 degrees
(at most (n+2)/3 fixed rays).  That reduction is a hand argument, not
checked.

| order | odd p | p = 2 |
|-------|-------|-------|
| 27 | none | none (F up to 9) |
| 28 | none | none (F up to 10), relying on 5 obstructions with one proof each |
| 29 | none | none (F up to 9), confirmed obstructions only |
| 30 | none for p >= 7; p = 3, 5 rely on the same 5 obstructions | interrupted: F = 0 at 6 of 8 parts, F = 2 at 12 of 32, F = 4 to 10 not started |

With the full search up to 26 this would give: a Kochen-Specker system
with at most 29 rays has no symmetry.  Validated against the full search
up to order 22 and on the system of Peres.

Other results
-------------

 * **Bases**: at least 10 (ten-bases.md).  A system with exactly 10 bases
   has at least 28 rays; four structures on 28 to 30 rays are open.
 * **Rational systems**: an explicit colouring of all integer rays that
   do not have three odd coordinates (arithmetic.md).  A system over Q
   needs at least 17 rays by arithmetic alone.
 * **Q(sqrt 2)**: all unit rays are colourable (arithmetic.md).
 * **Within master sets**: 31 is the exact minimum among integer rays
   with coordinates up to 4; nothing up to 30 in several small sets over
   Q(sqrt 3), Q(sqrt 11), Q(sqrt 13) and 184 one-parameter sets.
 * **Rigidity**: the system of Conway and Kochen has one embedding up to
   rotation, that of Peres two (conjugate).  The 31 candidates of order
   25 stay unembeddable after deleting any one edge.
 * **Connectivity**: a minimal Kochen-Specker graph is 2-connected; a
   vertex whose colour is forced to 1 needs at least 22 vertices.  The
   attempt to get 3-connectivity below 31 was interrupted.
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
 * Hand arguments not yet checked by a second reader: ten-bases.md, the
   reduction of symmetries to rotations, the parity colouring, the tree
   colouring over Q(sqrt 2).
 * Raw logs are outside the repository, in `~/ks-results/`.
