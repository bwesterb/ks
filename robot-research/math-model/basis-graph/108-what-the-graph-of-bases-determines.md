# What the graph of bases determines

Work in real dimension three. A structure consists of T distinct
triples on N rays, all covered. Its required right angles are the
pairs in these triples. Let H join triples sharing a ray. Let G
join rays sharing a triple. Assume no two triples share two rays
and G has no four-cycle, even with chords. Both tests are
necessary for distinct real rays.

Set

    c = 3T − N = Σ over rays (r−1),

where r counts the triples using a ray. A placement is faithful
if the rays are distinct and the only right angles are those
required. Rational means rational representatives, without unit
normalisation.

**Results, computer-assisted.**

* At **c ≤ 13**, existence of any placement is decided by
  determinant signs and two explicit exceptions on the 3-core
  of G. Whenever a placement exists there is a **faithful
  rational placement** where the orthogonality equations have
  full row rank.
* At **c ≤ 16**, if the structure has a placement then it admits
  a proper three-colouring of G. Each colour class by itself
  solves the basis equations.
* At **c ≤ 16**, an empty 3-core of G suffices for a faithful
  rational placement. This range includes 29 rays through
  fifteen bases. At fourteen bases on 29 rays we have c = 13,
  so the first result applies as well.

This extends [022](../loose/022-flat-realizations.md) to
arbitrary ray multiplicities at the same value of c. It also
gives rational representatives throughout the previous range.
For example, the last row of [starts.txt](starts.txt) uses
three perpendicular axes of squared lengths 3, 6, 2.

In a KS search the **extra** pairs of the eventual placement
must also be respected. The same H can have placements with
different extra pairs. These results do not imply that an
uncolourable placement admits rational coordinates preserving
all its constraints.

## 1. Recovering a structure

Every maximal clique of H of size at least two consists of the
bases containing one shared ray. Indeed if three bases meet
pairwise at three distinct rays, these form a triangle in G.
Each pair already has the third ray as its common perpendicular.
A different third member in one basis makes a four-cycle.
Hence every triangle in H uses a single common ray. Apply this
to triangles on a fixed edge. Likewise a four-cycle of H must
lie in one clique. Four different successive overlaps would
give a square in G, and a repeated overlap forces the common
clique by the triangle rule.

Conversely, make one shared ray per nontrivial maximal clique,
then fill each basis to size three with its own private rays.
This recovers the original structure up to isomorphism. It
explains why using H instead of the search's structures gives
no automatic reduction. It also gives

    c = Σ over nontrivial maximal cliques C of H (|C|−1).

To count basis-only colourings, take a family of pairwise
disjoint nontrivial maximal cliques. At each basis left
uncovered choose one private ray. If p(B) is the number of
private rays, the exact count is

    Σ over such families  ∏ over uncovered B  p(B).

The empty family and empty product are allowed. When every
shared ray occurs twice the families are matchings. A single
edge of a larger clique cannot be chosen on its own.

## 2. Two different reductions

Delete any basis with at least two private rays and remove the
rays left uncovered. Repeat. To restore a basis with one old
ray, rotate its two new rays in the plane normal to that ray.
Each unwanted equality or right angle with any other old ray
excludes finitely many rotations. A rational choice is possible
by taking the cross product of the old ray with a generic
integer vector and then taking the other mate. With no old ray
choose a generic rational frame. Different components can
likewise be put in general relative position using rational
rotations, for instance by the density of rotations from
nonzero rational quaternions. Proper three-colourings extend at
each step. This deletion reduces c by one when the basis has
one old ray, and leaves c unchanged when it has none.

Represent what remains by the bipartite graph of bases and
shared rays, with one edge per incidence. Both parts have
minimum degree two, the bases have degree at most three, and
the girth is at least ten. A four-cycle would be a repeated
pair, a six-cycle would contradict the triangle rule, and an
eight-cycle would give a square in G. The bipartite graph
recovers every remaining triple by adding one private ray at
each degree-two basis.

There is also a reduction in **G itself**. Repeatedly remove
vertices of degree at most two to reach its 3-core K. This
preserves the answer to proper three-colourability by greedy
extension. An isolated or pendant triple removed above does
not affect K. In geometry a degree-two ray may be forced by
the cross product of its two neighbours. It is necessary to
check that no such step creates a coincidence or an unwanted
perpendicularity. We do this by verifying complete coordinates.

When K is empty and a placement exists, there are exactly
**2N−3T−3** local real parameters up to rotation at any faithful
placement with at least one basis. Reverse the deletion order.
A vertex restored with zero, one or two old neighbours has
two, one or zero free parameters. Two distinct old neighbours
have independent normals, so this is a regular local chart.
The costs sum to 3T edges. Distinctness and the absence of
further right angles are open conditions. For a graph with
additional required edges the same proof subtracts one more
per edge as long as its 3-core remains empty.

## 3. Generating only the reduced diagrams

For a connected bipartite graph left in §2 let b count its
bases, s its shared rays, m its incidences. Then

    c = m−s = b−1 + cycle rank.

In particular b ≤ c. Start with any cycle of length 2j ≥ 10.
Its cost is j. Repeatedly make either addition.

1. Insert a path of k ≥ 1 edges with both endpoints old,
   allowing equal endpoints. All internal vertices are new.
   Respect the bipartition and require k plus the old distance
   between the endpoints to be at least ten.
2. Insert a path from an old vertex to an entirely new cycle,
   with all vertices after the first new. The cycle has
   length at least ten.

Each addition costs one plus the number of new bases. Preserve
the bound three on basis degrees. This is exhaustive. From any
proper connected subgraph reached so far, leave on an unused
edge and continue without immediate reversal. Minimum degree
two allows continuation until an old or a repeated vertex is
reached. Stopping at the first such vertex gives exactly the
two cases. The new cycles satisfy the length test.

[ears.py](ears.py) groups the results at each cost by refining
the bipartition and individualising vertices within tied cells.
The key includes a full reordered adjacency matrix. In
particular equal keys imply genuine isomorphism.

## 4. Recognition at c ≤ 13

For each remaining connected diagram use the 3-core K of its
ray graph. Reject if K fails the determinant signs of
[104f §2](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md).
Also reject if K is either of the following graphs, up to
renaming. Each word gives all pairs on its letters.

    A   ahi bfg cej aj bi cg de df dh
    Q   ajk bik cjm dil ehl fgm ah bg cd ef

A is impossible by
[105 §3](../local-freedom/105-eleven-rays-and-two-angles.md).
Here is a short check for Q. Take h,l,e as coordinate axes.
Rescale them as in
[105c §2](../local-freedom/105c-counting-equations-from-a-path.md)
to have

    a = (0,1,1),   d = (1,0,1),   D = diag(A,B,1),   A,B > 0.

The four displayed nonzero coordinates are necessary by
distinctness from the axes. Write U = (A+1)(B+1).
The rows below use the rule xyz meaning x is the common
perpendicular to y,z. Direct cross products of Dy,Dz give
the listed representatives up to scale.

    ild    (1, 0, −A)
    kai    (−B, 1, −B)
    bik    (1, A+1, 1)
    jak    (−B−1, −A, AB)
    cdj    (B, −AB−B−1, −AB)
    mjc    (B U, −A, B U + AB+B+1)
    fem    (1, U, 0)
    gbm    (B U + AB, −A, −AB(AB+A+B))

The last required product fᵀDg is A²B, impossible. These
exclusions work even allowing more perpendicularities.

For all other diagrams through c = 13, [geometry.py](geometry.py)
produces faithful integer representatives. For nonempty K
use one of the six starts in [starts.txt](starts.txt), in
alphabetical vertex order. The first four use witnesses
from [105](../local-freedom/105-eleven-rays-and-two-angles.md)
and [105b](../local-freedom/105b-first-irrational-angle.md).
The program tries integer vectors for free choices and
cross products for constrained choices. The certificate is
the final exact test of **every** pair for proportionality
and for the prescribed value of the orthogonality predicate.
Unsuccessful trials can never certify impossibility.

At all six starts we also check full row rank of the Jacobian
of the required dot products modulo 101. The row at i,j has
vector j in the three columns of i and vector i in those of j.
A nonzero minor remains nonzero over the rationals. A linear
dependence at the complete placement would restrict to one
on K. Indeed at each peeled ray the at most two coefficients
on remaining incident edges vanish by linear independence of
their other endpoints. Each row vanishes on radial scalings,
so the rank persists on projective coordinates. The local
dimension 2N−3T−3 thus holds at these placements as well.

## 5. Counts and replay

For c through thirteen the first five outcome columns after
Total partition the diagrams. The last column overlaps the
sign exclusions. At higher c only the empty-core placements
and the sign and proper-colouring checks are asserted.

| c | Total | Empty K | Fail signs | A | Q | Other nonempty K | No proper three-colouring |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5–7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| 8 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| 9 | 7 | 7 | 0 | 0 | 0 | 0 | 0 |
| 10 | 13 | 12 | 1 | 0 | 0 | 0 | 0 |
| 11 | 32 | 30 | 0 | 1 | 0 | 1 | 0 |
| 12 | 102 | 100 | 1 | 0 | 0 | 1 | 1 |
| 13 | 315 | 294 | 16 | 0 | 1 | 4 | 0 |
| 14 | 995 | 920 | 16 | | | 59 | 1 |
| 15 | 3,664 | 3,533 | 41 | | | 90 | 6 |
| 16 | 14,164 | 13,218 | 571 | | | 375 | 12 |

For proper colouring use direct backtracking on K, trying all
colours free at the next vertex. Every failure also fails
the signs. The absence of extra pairs in the graph being
coloured is essential. For example, a placement of the bases
of an actual KS family may have many additional pairs.

From this directory with Bash and Python 3, assertions enabled,

~~~bash
set -eo pipefail
python3 -B ears.py 13 | python3 -B geometry.py
python3 -B ears.py 16 | python3 -B geometry.py
~~~

There are 475 connected diagrams through cost thirteen,
19,298 through sixteen. Neither replay uses an archive of
structures or a KS solver.
