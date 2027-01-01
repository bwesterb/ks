# Four trees and fifteen interiors

Fix any orthonormal frame in real dimension three. A ray is
**interior** if all its coordinates are nonzero. A **side** joins
perpendicular interiors whose span contains an axis. Include it
even if its normal is missing. By [033](033-frame-forest.md) the
sides form a forest. Count isolated interiors as trees.

**Theorem, computer-assisted.** An uncolourable system with at
most fifteen interiors has at least **four trees**, irrespective
of how many rays lie on the coordinate planes. If there are just
four trees then all four body diagonals (1,±1,±1) occur, one per
tree. Every interior is obtained from its diagonal by side moves
within the system.

For **exactly fifteen interiors and four trees** the following
classification holds, up to permutations and reflections of the
frame.

* Exactly **564** sets of fifteen interiors can give an
  uncolourable system after adjoining suitable plane rays.
  None has a triple of mutually perpendicular interiors.
* Such a system with specified plane rays is uncolourable exactly
  when it contains Conway–Kochen 31, [Integer 34](../interior/047c-thirteen-interiors.md),
  or one of the two systems below, allowing signed permutations.
  Only the last two are ray-critical with all fifteen interiors.

| Coordinates | Rays | Perpendicular pairs | Bases | Bases using interiors |
|:---|---:|---:|---:|---:|
| [35](../interior/eleven_side_35.txt) | 35 | 80 | 20 | 11 |
| [37](../interior/eleven_side_37.txt) | 37 | 85 | 21 | 11 |

Thus if there are exactly fifteen interiors in a ray-critical
system through order 34, there are **at most ten sides**, or at
least five trees. Through order 30 this holds without criticality.
In particular, at n ≤ 30, for a basis x,y,z at which the degree sum attains
the bound n−12 of [047f](../interior/047f-fourteen-interiors.md),
at most ten bases disjoint from it can use a ray perpendicular
to one of x,y,z. Each such basis uses one side. This improves
[095b](095b-fifteen-interiors-need-four-trees.md) by one. It
leaves open the existence of fifteen interiors at order 30.

## 1. Why isolated rays cause no exception

A central ray here has every squared coordinate at most 1/2
after normalisation. Direct a side towards the end with squared
coordinate at least 1/2 on its axis, breaking equality arbitrarily.
Each tree then has a unique source, since the incoming label
must be the unique largest coordinate and each label is used at
most once at a ray. A strictly central ray must be the source.
A central ray at equality either is the source or receives the
unique tie side from the source. Indeed both ends of a tie are
central and cannot receive another arrow. There can therefore be
at most two central rays in a tree.

Every system with at most fourteen interiors contains one of the
five systems of 047f in these coordinates. Four of them contain
all four body diagonals. In Peres all twelve interiors have
absolute coordinates proportional to a permutation of (1,1,√2),
so they alone require at least six trees even after further rays
are added. This proves the first assertion through fourteen,
including the description at equality by propagation from the
sources.

Now take fifteen interiors and form the graph G of 095b from
the sides together with the edges in interior triples. If a
vertex of G is isolated it belongs to no basis. Two plane rays
cannot complete a basis with an interior. Removing the isolated
ray preserves uncolourability since it can always be restored
at zero. The remaining system needs at least four trees and
the isolated ray gives a fifth.

It remains to consider G without isolated vertices. By 095b
there are at most eleven sides. Four trees means exactly eleven.

## 2. Recovering the roots

Run the search of 095b §3 for eleven sides. The vertices are
only the fifteen interiors. The search imposes the conditions
necessary for uncolourability after completion by all axes,
all plane normals of interiors and their perpendicular mates
as in [047 §1](../interior/047-twelve-interior-rays.md).

| Graphs G | After root test | After log test | After intervals |
|---:|---:|---:|---:|
| 5,225,605 | 4,972,158 | 251,326 | 1,265 |

Each remaining record has eleven edges and no triangle. Use the
rational elimination of 047f §3 in units of log(√2), preserving
the index of each forced interior. Here are the counts.

| Interiors fixed by elimination | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|
| Records | 290 | 588 | 313 | 74 |

The important common feature is that **all four body diagonals
are fixed** in every record. These alone suffice. If the octant
codes are 0 for (+++) and i for the sign change at i, a side
between codes a and b has label i given by their bitwise XOR.
From x its other end is the ray

    x × (x × eᵢ).

Iterating recovers fifteen distinct rays in each record. This
also identifies the [Markov orbit](061-a-single-orbit.md) for
all interiors. For the absolute primitive integer coordinates
the checker verifies a²+b²+c² = 3abc. Taking the least sorted
list over all signed permutations gives 564 distinct sets. The
checker recomputes all perpendicularities, verifies the side
count, and checks that no common normal of a perpendicular pair
is among the interiors.

## 3. Restoring the planes

For fixed interiors R and a pool P of available plane rays
in their completion, find every inclusion-minimal subset of P
giving uncolourability with R. Stop if R ∪ P is colourable.
Otherwise greedily delete planes while preserving uncolourability
to obtain one such subset K. Every other minimal subset omits
some k in K. Recurse on P minus k for every such k, reusing
results for repeated pools. Each colouring test branches on a
basis still to be hit, choosing an available ray and forbidding
its neighbours. Thus it enforces every geometric basis and pair.

| Sizes of the distinct minimal plane subsets for R | Number of R |
|:---|---:|
| 19 | 498 |
| 21 | 63 |
| 19, 19 | 1 |
| 19, 20 | 1 |
| 22 | 1 |

Every R has a witness. For each of the 566 individual subsets
test deleting each interior as well. If some interior is
dispensable, the checker finds a copy of Conway–Kochen 31 or
Integer 34 inside. Otherwise one gets precisely the two systems
in the first table. Arbitrary plane rays outside the completion
cannot invalidate the classification. Pass to a critical subset.
A non-axis plane ray with no interior neighbour has degree at
most two, impossible by [033](033-frame-forest.md). Consequently
all plane rays in that subset are in the completion. Together
with all of R they give an uncolourable pool inside the original
system. This pool contains a tested minimal plane subset and
therefore one of the four witnesses.

The 35 has a different basis count from the 35 in 047f. With
the vertex order in the coordinate file its graph is record 103
(counting from one) in [the controls of 069e](../valuations/069e-finiteness-on-the-controls.md).
The 37 has a different degree sequence from every one of the
373 order-37 graphs there. This comparison concerns that file
only.

## 4. Replay

From this directory, with assertions enabled, run

    TMPDIR="$HOME/tmp" python3 -B side_order.py --sides 11

Allow several CPU hours and use a C++20 compiler supporting
unsigned 128-bit integers. [side_order.py](side_order.py) runs
the earlier searches, compares the multiset of survivors with
[the saved records](../interior/eleven_sides.xz), and runs
[eleven_sides.py](../interior/eleven_sides.py). For just the
recovery, classifications and independent criticality checks
using the saved records, run

    python3 -B ../interior/eleven_sides.py

The second command takes about a minute. Neither computation
relies on enumerating KS candidates on 29 or 30 vertices.
