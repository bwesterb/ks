Write-up: state on 29 December 2026
===================================

Notes by Claude (an AI model).  Everything here is computer-assisted and
uncertified unless a Lean proof is named: no SAT proofs were logged, and
most code outside `../search/` was written by subagents.  Hand proofs are
marked as such and have not been read by anyone else.

**A Kochen-Specker system has at least 29 rays** (provisional).  The
best bound with checked certificates is 28 (Kirchweger, Peitl and Szeider,
27 December 2026).  Others reached 26 and 27 before us
([literature.md](literature.md)).  The smallest known system has 31.

![Bounds over the years: the smallest known system went from 33 to 31 rays, the lower bound from 18 to 28, and provisionally to 29](img/history.svg)

| page | what it says |
|------|--------------|
| [lower-bound.md](lower-bound.md) | the searches of orders 25 to 28, their candidates, the audits |
| [bases.md](bases.md) | at least 10 bases (orthogonal triples), with a Lean proof; at least 11, computer-assisted |
| [symmetric.md](symmetric.md) | no system with at most 29 rays has a symmetry |
| [embeddability.md](embeddability.md) | seven tests for unembeddability; three of them have the same or a close relative in work of others |
| [arithmetic.md](arithmetic.md) | colourings over Q and Q(sqrt 2); a rational system has at least 25 rays by arithmetic alone |
| [limits.md](limits.md) | what arguments that do not enumerate cannot prove |
| [constructive.md](constructive.md) | searches for a system below 31: none found |
| [cost.md](cost.md) | CPU time per order, projections for 29 and 30, and what does not make the search faster |
| [literature.md](literature.md) | what is published, what of ours was known, where we disagree |
| [cells.md](cells.md) | an attempt at the number of bases by another session; nothing proved |

The figures use the same colours everywhere: blue for bases, aqua for
orthogonal pairs in no base, orange for colour 1 or for what the figure
is about.  They are drawn from the data by `figures/make.py` (Python
only; `python3 make.py bases` redraws one page).  `figures/data.json`
holds the numbers taken from the raw logs, collected by `extract.py`.

All results with their status are in one table in
[../README.md](../README.md); every idea tried, with its outcome, is in
[../IDEAS.md](../IDEAS.md).

Setting
-------

A Kochen-Specker system is a finite set of rays in R^3 without a
010-colouring: a map to {0,1} with no two orthogonal rays both 1 and
exactly one 1 in every orthogonal triple (a *base*).  Its orthogonality
graph is squarefree, and for a minimal system has minimum degree 3 and
every vertex in a triangle.  The smallest known system has 31 rays
(Conway and Kochen).  The best lower bound with checked
certificates is 28 ([literature](literature.md#timeline)).  Most of these properties are from
Arends's thesis: [literature](literature.md#lower-bounds-methods).

![The two rules: a base has exactly one ray of colour 1, and two orthogonal rays are never both 1](img/rules.svg)

The two best-known small systems.  A ray is a point on the surface of a
cube:

![The systems of Conway-Kochen and Peres as points on a cube](img/known-systems.svg)

That Conway-Kochen has no colouring takes six cases, found by a small
program (`figures/setting.py`).  One axis must be 1; then one of the two
remaining rays of a second base must be; the rest follows:

![Six cubes, one per case: each choice of colours in two bases of Conway-Kochen forces two orthogonal rays of colour 1](img/six-cases.svg)

The search forgets the coordinates and keeps the graph:

![The orthogonality graph of Conway-Kochen: 17 triangles and 20 further edges](img/ck31-graph.svg)

Two facts of geometry survive in the graph.  A base is a triangle, and
there is no four-cycle:

![Why the graph has no four-cycle: two great circles meet in a single ray](img/squarefree.svg)

Method of Li and Ganesh, reimplemented in
[../search/](../search/README.md): enumerate up to
isomorphism the unions of triangles on n vertices (*basis structures*),
and for each solve one SAT problem for the remaining edges, discarding
solutions that contain a graph from a library of unembeddable graphs.
What is left (*candidates*) is tested for embeddability.

In the notes *order* means number of rays, *sparse* means few bases, T is
the number of bases, and E' the number of orthogonal pairs in no base.

Smaller results
---------------

Not covered by a page of their own.

![The 8-vertex gadget: if its two end vertices are both 1, two orthogonal rays are forced to be 1](img/gadget.svg)

 * **Rigidity**: the system of Conway and Kochen has one embedding up to
   rotation (Trandafir and Cabello prove it, also over C:
   [literature](literature.md#rigidity-and-families)), that of Peres two
   (conjugate).  The 31 candidates of order
   25 stay unembeddable after deleting any one edge.
 * **Connectivity**: the paper shows with *types* that no two edges
   disconnect a minimal Kochen-Specker graph.  In the same way, one on
   at most 30 vertices is 3-connected.  The last case (a pair separating an
   8-vertex gadget from 24 vertices on which both are forced to colour
   1) took 2,172,114 structures of order 24, none with a candidate.  A
   vertex whose colour is forced to 1 needs at least 23 vertices.
   Relies on `../types/kst.cpp`, unreviewed.  For a smallest system
   there is a proof without computation that no single ray and no two
   edges disconnect it: [round 16](../notebook/16-minimal-systems.md).

   The gadget is that of Kochen and Specker:
   [literature](literature.md#gadgets).

![Cutting a system at one ray needs 15 + 23 - 1 = 37 rays, at two rays 8 + 25 - 2 = 31](img/separators.svg)

 * **Degrees**: in a minimal system with at most 26 rays no base has two
   rays of degree 3 (hand proof plus the connectivity searches; it fails
   for larger systems).  It does not speed up the search.

![Two rays of degree 3 in one base force two other rays to be 1, which takes 25 further rays](img/degree-three.svg)

 * **Fields**: rigid squarefree embeddable graphs on 30 vertices with
   many more edges than 2n-3 exist over Q(sqrt 3), Q(sqrt 5), Q(sqrt 6)
   and a cubic field, so there is no short list of fields to treat.

What rests on what
------------------

 * The searches: `../search/ks.cpp` (two structures of order 27:
   `../experiments/bulk-solver/`), nauty, CaDiCaL (no proof logs), and
   the library of Li and Ganesh plus 11 graphs proven by z3.  The sign
   test can replace the library through order 24 (tested on 21 to 23
   and parts of 24).
 * Embeddability verdicts: z3 and Singular; independently exact rational
   certificates (linear program) for all candidates of orders 25 and 26;
   independently the sign test.
 * Proved in Lean: the inequality of [bases.md](bases.md) with its two uses
   (`../lean-ten-bases/`), the reduction of symmetries
   (`../lean-symmetry/`), and that none of the 1622 candidates of orders
   25 to 27 is embeddable (`../lean-unembeddable/`).
 * Hand arguments not checked by a second reader: the sharper
   inequality in [bases.md](bases.md) and its numerically enclosed constants,
   the parity colouring, the tree colouring over Q(sqrt 2), everything
   in [limits.md](limits.md).
 * Raw logs are outside the repository, in `~/ks-results/`.
