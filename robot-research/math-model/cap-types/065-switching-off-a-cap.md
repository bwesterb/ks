# Switching off a whole cap costs fourteen rays

Take finitely many distinct real rays in dimension three. Require
at most one 1 per perpendicular pair and exactly one per listed
orthogonal triple. Let A be a set of r marked rays that can be
oriented with **all mutual dot products positive**. This includes
any subset of one open 45° cap, by orienting towards its pole.
The type on A consists of the words which extend to a colouring.

**Theorem, partly computer-assisted.** For r ≥ 3 the exact minimum
order of a family forbidding the all-zero word on A is

    max(14, r+7).

The same sharp value holds if the marks must fit inside one open
45° cap. In particular **on any thirteen real rays, all the rays
in any one such cap can simultaneously be given zero**.
The examples attaining the minima have integer coordinates.
We allow other unmarked rays inside the cap. No positive words
are required, though for r = 3,4 the examples admit every one
of them.

The unrestricted cost can be lower. With independence alone it
is r+5 for r ≥ 5 by [056bv](../base-types/056bv-many-zeros.md).
That construction marks five normals around a pentagon.
The orientation requirement excludes it.

## 1. The pentagon rule

Take any cycle of five perpendicularities on distinct rays xᵢ.
Each edge has a normal, whether or not present. **At most three
of these normals can belong to A, and three must be consecutive.**

Indeed take signs giving positive dot products on all five
diagonals. To see directly that this works, put x₀,x₁ on the
first two axes. By axis and ray signs write

    x₂ = (a,0,b),   x₄ = (0,c,d),   x₃ ∼ (bc,ad,−ac)

with a,b,c,d positive. No entry shown nonzero could vanish,
by distinctness and the absence of a four-cycle. Choose x₃
with the sign displayed. All diagonals now have positive dot
products.

For nᵢ = xᵢ × xᵢ₊₁ the dot products nᵢ·nᵢ₊₁ are negative and
nᵢ·nᵢ₊₂ positive, by the dot product of two cross products.
A nonconsecutive triple of edges has just one adjacent pair.
The product of its three mutual dot products is negative and
cannot change with the signs of its normals. Every four edges
contain such a triple.

In particular, on a pentagon with all five edge bases required,
an island selection must **meet the pentagon itself**. Otherwise
at least four of the five normals would be selected. With four
of the five bases required, an island avoiding the pentagon
must miss one of these four, with the three met edges consecutive.

## 2. A small graph bound

Set A to zero. On the remaining rays take the graph H of all
perpendicularities. We may impose every triangle of H, since
this only makes colouring harder. Every other requirement is to
hit an edge xy with normal in A. Call these edges marked. They
are in no triangle of H by uniqueness of the common normal.

The components of H are now independent problems. In any one
component where no colouring works, let m count the vertices
and b the distinct normals of the marked edges. We claim

    m ≥ 7,            m+b ≥ 14.                                  (1)

If b ≤ 2 and m+b < 14, use the two-zero theorem
[051c](../connectivity/051c-sharp-two-zeros.md), adjoining
a spare mark if needed. If b = 3 use
[056bt](../base-types/056bt-three-zeros.md). For m ≤ 9 the
following smaller enumeration covers every b and also proves
the first assertion. This suffices since m ≥ 10 and b ≥ 4
already give the second assertion.

Generate connected simple graphs without four-cycles through
order nine. Impose every triangle and every pair exclusion.
For an independent set hitting the triangles record which
edges off the triangles it hits. A mask of marked edges fails
when no record contains it. Require the rule of §1 on every
pentagon. Retain the inclusion-minimal failures only. Any
failure consistent with the pentagon rule has such a submask.

| m | Connected graphs | Failing masks | Counts by numbers of marked edges |
|---:|---:|---:|---|
| 1 to 6 | 1, 1, 2, 3, 8, 19 | 0 | |
| 7 | 57 | 1 | 7 × 1 |
| 8 | 186 | 3 | 6 × 1, 7 × 2 |
| 9 | 740 | 45 | 5 × 8, 6 × 12, 7 × 24, 9 × 1 |

Try assigning the marked edges to at most 13−m normals.
Two edges with one normal must have endpoints at graph
distance **at least three** between the two pairs. All four
are in one plane in which each ray has only one perpendicular.
A common neighbour of endpoints from different pairs would
have to be their normal, outside H. Also two distinct normals
cannot share two endpoints. These tests alone rule out
every assignment to 13−m normals.

At m = 7 the only failure is the seven-cycle with all seven
edges marked, necessarily with seven different normals.
This proves (1), hence the lower bounds. It also proves a
statement about any forced cut in a KS system. After switching
off an arbitrary open 45° cap, **some single component of the
remaining graph** requires at least seven rays and, with the
cap normals actually needed there, at least fourteen.

Run `python3 -B zero.py` here. The [checker](zero.py) uses
only the standard library. For connected generation adjoin
a vertex with a nonempty neighbourhood whose members have no
common neighbour in the old graph. This is precisely the test
for creating no four-cycle. Completeness follows by deleting
a leaf of a spanning tree in reverse. The two rounds of vertex
invariants only group the isomorphism tests. Every suppression
requires an adjacency-preserving bijection. The table was
also reproduced with nauty `geng -cfq` for generation.

## 3. Integer examples

The function `examples()` in the checker lists all coordinates,
with the marked rays last. These are counts for those examples.
They assert sharpness for order, with no minimisation of the
other columns. All geometric bases are imposed.

| r | Pole | Bases | Extra pairs | Words that extend |
|---:|---|---:|---:|---:|
| 3 | (19,21,9) | 6 | 6 | 7 |
| 4 | (13,−25,−2) | 5 | 8 | 15 |
| 5 | (9,−21,19) | 5 | 8 | 25 |
| 6 | (1,1,−2) | 7 | 1 | 25 |
| 7 | (0,0,1) | 7 | 0 | 29 |

The checker tests all binary rows, distinctness and the strict
cap test 2(p·x)² > (p·p)(x·x) at every mark.

For seven marks one can check everything by hand. Take the
seven-cycle

    (2,0,1), (−1,4,2), (−2,−1,1), (4,−5,3),
    (4,5,3), (−2,1,1), (−1,−4,2).

Mark the normal of each consecutive pair, including the last
and first. In order they are

    (4,5,−8), (2,−1,3), (1,5,7), (3,0,−4),
    (1,−5,7), (2,1,3), (4,−5,−8).

The squared third coordinate is greater than the sum of the
other two squares in each. Zero on all marks requires the
seven-cycle to alternate. Any further marks may be chosen
generically in the cap, avoiding existing perpendicularities.
For example choose successively rational directions in the
open cap outside finitely many forbidden planes and lines,
then clear denominators.
