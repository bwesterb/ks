# Two rays of multiplicity three at twelve bases

Consider a ray-critical uncolourable family of at most thirty
distinct real rays in dimension three. Require all perpendicular
pairs and all geometric bases. Suppose there are exactly twelve
bases. Write r(x) for the number of bases containing x.

**Theorem, computer-assisted.** The rays with r = 3 are pairwise
nonorthogonal. In particular any basis of total multiplicity
seven must have multiplicities **(3,2,2)** in some order.

Indeed r ≤ 3 by [027c](../zero-arcs/027c-nine-required.md).
By [056e](056e-seven-through-thirty.md), a basis has total
multiplicity at most seven. A perpendicular pair with both
multiplicities three would belong to a geometric basis. Otherwise
its completion is a frame met by six different bases, so only six
avoid it, contradicting 056e again. The third ray in the basis must
be private, meaning a ray of multiplicity one. We rule out such a basis below.

The search uses each **actual perpendicular pair** as a variable.
In each coordinate plane there can be two pairs of perpendicular
normals, whose separate contacts matter. Choosing the names of
the paired normals by their signs lets the search use degree
bounds, order tests and colourings together.

## 1. Seven bases outside the frame

Let B be a basis of type (3,3,1), used as coordinate axes 1,2,3
in that order. Write Hᵢ for the plane normal to axis i. There are
four further bases through the axes, two each through axes 1
and 2. They give two pairs of perpendicular non-axis rays in each
of H₁,H₂. No such pair is in H₃.

The seven remaining bases are the **residual bases**. As in
[056](056-six-after-deleting-a-basis.md), a residual basis is
either three interiors, rays with all coordinates nonzero, or
a side, with a plane normal h in Hᵢ and two interior rays.
Let sᵢ count the sides in plane i. We have

    1 ≤ sᵢ ≤ 2.

For the upper bound, 7−sᵢ bases are untouched at axis i,
meaning that they avoid both the axis and its neighbours.
Use [024d](../single-centre/024d-five-untouched.md).

For the lower bound first take i = 1. If there is no such side,
delete all three bases through axis 1. Axis 1 has just one
neighbour among the remaining nine bases, axis 2. Axis 3 is
private and all four mates of axis 1 in the other two bases
through it must be private. Colour the remaining nine with axis
2 zero by [057c](../type-costs/057c-one-and-two-terminal-table.md).
Give the other five neighbours of axis 1 zero and select axis 1.
This is impossible. The argument for axis 2 is the same.

At axis 3, use ray-criticality. Each ray occurs in a basis and
each private ray has an extra neighbour, a perpendicular ray
outside its basis. Otherwise it could be restored at zero or at
the missing value of its basis. The extra neighbour of axis 3
lies in H₃ and occurs in a side. This proves s₃ ≥ 1.

Let g = 7−Σsᵢ. Thus 1 ≤ g ≤ 4 residual bases are interior
triples. Write m for the number of distinct interiors and p for
the excess of their occurrences over m. By
[047c](../interior/047c-thirteen-interiors.md),

    14 ≤ m = 14+g−p ≤ 18.

Besides the interiors there are eleven rays in B and the four
further bases through its axes. Write a for the number of
remaining rays. They are the **unpaired normals**, those on sides
without a perpendicular mate in their plane. We have a ≥ 1
by s₃ ≥ 1. Hence the order N is at least 26. If δ = Σsᵢ−a,
then

    N = 11+a+m,             p = 32−N−δ.

## 2. Which directions can coincide

Use the octant labels of [056 §3](056-six-after-deleting-a-basis.md).
The words on the residual bases are

| Type | Words |
|---|---|
| Interior triple | 012, 013, 023, 123 |
| Side of label 1 | 01, 23 |
| Side of label 2 | 02, 13 |
| Side of label 3 | 03, 12 |

An octant common to all g interior words must be missed by a
side of each label, by the sign test of 056. At label i the sign
of an interior is the sign of the product of its other two
coordinates. It is positive exactly in octants 0,i.

A non-axis ray h in Hᵢ is perpendicular to interiors of only one
sign, since they all project onto the same line in Hᵢ. Its mate
in that plane is perpendicular only to interiors of the opposite
sign. Use the signs to name the two members of each pair. With
these names, assigning a side to a given pair specifies its
normal. The two sides of one label can have separate unpaired
normals, or the same one if their words agree. Either or both can
also use paired normals if present, with all assignments of the
pairs allowed.

The only remaining possible identifications are of occurrences
of an interior in the same octant. Identify disjoint sets of two
or three occurrences with total saving p. Two different bases
cannot share two rays. A repeated interior cannot lie on two
sides of the same label, since it determines its unique normal
in that plane. As throughout, a square is impossible by uniqueness
of the common perpendicular. Every geometric triangle must be
among the twelve bases.

The checker identifies permutations of the residual bases,
relabelings of the paired groups within each plane, sign changes
on the axes, and interchange of axes 1 and 2. First reduce the
words and normal assignments, retaining all maps to their
canonical ordering for the interior identifications. It suffices
to record the word, the paired or unpaired status of each normal
and which sides use a common pair or a common unpaired normal.
The sign convention fixes the rest.

## 3. Necessary contacts

In plane i there are uᵢ = 7−sᵢ untouched bases. Weight each
interior by its number of occurrences in these bases. This gives
r(x) for an interior x except that one occurrence is subtracted
if x lies on a side of label i. Apply
[051l](../connectivity/051l-quadrant-switches.md) to the interior
neighbours of a single unpaired normal or a perpendicular pair of
normals. In either case these neighbours form a projection group.

* With an unpaired normal the total weight is at most uᵢ−4.
* For a paired group the total is at most uᵢ, each octant has
  weight at most uᵢ−3 and at most one octant can attain that
  bound. Indeed one group meets an untouched basis in at most one
  ray. The four projected directions of a group correspond to the
  four octants, since the projections have both coordinates
  nonzero. Their weights have range at most uᵢ−4. Thus a weight
  of uᵢ−3 forces all three others to be one.

A single interior outside all such groups also has weight at
most uᵢ−4, by the singleton group of 051l. This permits testing
individual occurrence counts before the neighbours are known.

A private unpaired normal h on a side of label i has **another
interior neighbour**. Select an axis different from i that occurs
three times. This meets three bases. Omit the side of h and
meet the remaining eight with the prescription, by 027c.
If the side is unhit, h could be selected unless it has an
additional interior neighbour. Indeed axis i is already zero
and no other plane ray can be a neighbour of h. The same
conclusion holds for a repeated unpaired normal if all its mates
are private. Omit both sides, erase those private mates and
select the normal. For a private normal the new neighbour uses
at least one unit of the allowance uᵢ−4 in addition to the weights
of its own side endpoints.

## 4. Fitting perpendicular pairs

Start with the three pairs of each basis and the extra pairs of
the axes with unpaired side normals. Every further perpendicular
pair is either two interiors of different octants or an interior
and a plane normal of the appropriate sign. In particular two
non-axis plane rays in different planes have just one common
nonzero coordinate and cannot be perpendicular.

For every ray x let

    k(x) = Σ_mates y (r(y)−1) + Σ_extra neighbours y r(y).

The number of bases containing a neighbour of x is k(x)+r(x).
Indeed a basis missing x cannot contain two neighbours of x,
since the third ray would equal x. By 024d we have k(x) ≤ 7−r(x).

On every extra pair xy,

    k(x)+k(y) ≤ 8.

In fact the two lists of bases touched by neighbours overlap
exactly in the r(x)+r(y) bases containing x or y. Any further
overlap gives a triangle on the extra pair or a square. Thus the
bound follows by
[Rule 2](../../notebook/22-colouring-rules.md). Reserve at least
one future unit of k for each extra neighbour still needed for
the private degree condition or §3.

For the geometric test use the signed logarithmic comparisons
of [047d](../interior/047d-orders-of-signed-log-ratios.md) on
the interiors. Feed every interior edge into the comparison
test. Whenever two interiors are neighbours of a common normal
or opposite members of one plane pair, equate their signed log
values in that projection, just as in 056e. It suffices to do
this with one representative of their group.

Finally list all independent transversals of the initial graph.
Every one must contain at least one of the proposed further
perpendicularities. This gives a row of possible pairs, any one
of which blocks the transversal. Also add a row of possible
neighbours whenever the initial extra degree is short by one.
At a search node choose a shortest unhit row after removing
impossible pairs. Branch on its first true pair, imposing the
degree, projection, square, triangle and order tests at every
addition. An empty row is a contradiction. A node at which
every row is hit would be reported for further analysis.

## 5. Reproduction

Run in this directory with Python 3 and a C++20 compiler.

    python3 -B high_frame.py

[high_frame.py](high_frame.py) implements the word and incidence
calculation and rejects initial squares and extra triangles.
[high_frame.cpp](high_frame.cpp) uses the code of
[047d](../interior/log_order.hpp) widened to 64-bit masks.
The optional tests for omitting B are inactive here, since each
sᵢ is positive.

| Rays | Initial forms | Nodes | Unresolved leaves |
|---:|---:|---:|---:|
| 26 | 19,468 | 173,807 | 0 |
| 27 | 42,237 | 649,542 | 0 |
| 28 | 29,603 | 1,822,667 | 0 |
| 29 | 7,822 | 5,053,281 | 0 |
| 30 | 1,266 | 16,492,032 | 0 |

All 100,396 forms close in 24,191,329 nodes, taking about seven
minutes on one CPU.
