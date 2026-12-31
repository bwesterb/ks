# Twelve rays outside two planes with absent normals

**Theorem, computer-assisted.** Let a finite uncolourable family
of distinct real rays in dimension three omit two distinct
directions X,Y. At least **twelve rays lie outside X⊥ ∪ Y⊥**.
The order of the family is unrestricted.

Use [047f](../interior/047f-fourteen-interiors.md) for orthogonal
X,Y, taking the interiors of the orthogonal frame. Suppose X,Y
are nonorthogonal. Pass to a ray-critical uncolourable subset,
imposing all geometric bases and perpendicularities throughout.
Every ray belongs to a basis and has degree at least three. In
fact a ray outside all bases can be restored at zero, and one
of degree two can be restored to complete its basis.

## 1. Eleven would give at most 27 rays

Use the notation of
[057zn](057zn-outside-two-planes.md). The set F of rays off
the two planes has at least eleven members. Suppose it has
exactly eleven. Let h be the common perpendicular of X and Y,
and let H indicate that h is present. The X-leaves are rays
in X⊥ other than h, and similarly for Y. Write Lₓ,Lᵧ for
the two numbers of leaves.

Every basis is of one of four kinds. It can be a triple
in F, a pair in F completed by a leaf, a pair in F completed
by h, or a singleton in F completed by one leaf from each
plane. Use t,a,b,e,s for the counts, distinguishing the
two types of leaves in the second kind. Thus there are
T = t+a+b+e+s bases. Use a for X and b for Y.

Adjoining just Y yields exactly 11+Lₓ other rays nonorthogonal
to Y. Thus Lₓ ≥ 7 by
[030c](../active-extension/030c-eighteen-nonorthogonal.md).
By (1) of 057zn,

    7 ≤ Lₓ ≤ s+a ≤ 8−e.

Interchanging the centres gives the same bounds on Lᵧ,s+b.
In particular e ≤ 1 and **e = H**, since h must occur
in a basis if present. Consequently

    N = 11+Lₓ+Lᵧ+H ≤ 27−e.

This reduction makes the full calculation small. For a ray
v let r(v) be the number of bases containing it. We have

    r(v) ≤ min(4,T−9),        T ≥ 11.

Indeed degree at most N−19 by 030c gives the four. The
other bound is [027c](../zero-arcs/027c-nine-required.md).
At T = 10 all bases would have to be disjoint, requiring
thirty rays.

## 2. Bases from the graph on F

Use the complete perpendicularity graph on F. There is no
square and no isolated vertex. Indeed a vertex has at most
one neighbour in each plane. Generate these graphs as in
[057zm §2](057zm-ten-common-nonorthogonal.md). The numbers
on ten and eleven vertices are 5,069 and 25,181, or
3,839 and 20,112 after removing graphs with isolated
vertices.

Take all triangles of this graph. For e = 0,1 take

    3 ≤ mₓ ≤ mᵧ ≤ 4−e,     a = 11−s−e−mₓ,     b = 11−s−e−mᵧ,

using the freedom to exchange the planes. These m values
are precisely the two block counts of 057zn. Try each
possible s with nonnegative a,b and 2a+2e+s ≤ 11. Use
T ≥ 11 and require

    t+b ≥ 4−e

by (2) of 057zn, since its indicator δ is at most H.

Choose the set of s singleton vertices. By the quadratic
of 057zn no vertex of F has three neighbours in the set
and no triangle lies in the set. Mark a,b,e edges outside
triangles with X,Y,h respectively to specify their completions.
Marked edges use no singleton vertex. The X,h marks together
form a matching and so do the Y,h marks together. Require
that every vertex occurs in a basis and check its multiplicity
bound. A vertex at an h mark has no further neighbours
outside F and must have degree at least two within F.

## 3. Assigning leaves and the remaining perpendicularities

For each plane take the two endpoints of every pair marked
with that plane as a unit. Also take each singleton vertex as
a unit. Give each unit one leaf of that plane and use every
leaf, since it must occur in a basis. For Lₓ between seven
and 8−e on the X side, partition the units into Lₓ groups
in order of first use. Similarly for Y. Two singletons
cannot use the same leaf. Their opposite leaves would
also have to coincide by uniqueness of the common
perpendicular with the opposite normal.

On either side, outside the units and any h pair, try
each vertex with a contact to any one leaf or none. A
vertex of degree one in F must have a contact on each
side. This uses its degree of at least three and the fact
that h, if a neighbour, would be its only one outside F.
In forming a group, two different units or additional
contacts cannot have adjacent members, which would add
a basis, or members with a common neighbour in F, which
would give a square.

Join the resulting assignments on both sides. Insert every
specified edge including the cross pair at each singleton.
If h is present enumerate all subsets of its possible further
neighbours in F. These are vertices assigned no leaf on
either side. Use X and Y temporarily as two additional
vertices adjacent to their respective planes for the
square test only. Require exactly T triangles on the original
vertices and check the multiplicities there.

Only the edges among the leaves and h are still open.
Forbid new triangles on the original vertices and squares
even with X or Y. At each node use the degree and contact
bounds in [057zj §4](057zj-eight-off-frame.md). In detail,

* Require an extra neighbour at each private ray and
  each shared ray with at most one shared mate, by
  [046f §1](../winner-backup/046f-both-mates-and-high-rays.md).
  A mate shares a basis and an extra neighbour does not.
  Reserve one unit in degree and k while still missing it.
* Use k(v) equal to the sum of r−1 at mates plus the sum of
  r at extra neighbours. Require degree at most N−19 and
  r+k at most T−6. At extra pairs the degree sum is at most
  N−15 and the sum of k values is at most T−4.
* On a basis the degree sum is at most N−12 and the number
  T−1 + Σ(r(v)−1−k(v)) of entirely interior triples is
  nonnegative, summing over the three members.

Each required extra neighbour gives a list of possible
edges. An independent selection meeting the bases gives
a list of possible edges inside it, one of which must be
added to prevent that selection. Look for such a selection
with few options. Branch on the first edge added from a
shortest list. An empty list excludes the node. If no
selection remains and all extra neighbour requirements
are met, count an unresolved node.

## 4. Reproduction

Use [external_planes.py](external_planes.py) with
[external_planes.cpp](external_planes.cpp) and the graph
generator of [two_planes.py](two_planes.py). Run with
assertions and a C++20 compiler.

```sh
python3 -B external_planes.py
```

The check gives the following counts.

| Stage | Count |
|:---|---:|
| Graphs on F | 20112 |
| Covered markings before the multiplicity and h tests | 529985 |
| Retained markings | 225898 |
| Assignments of leaves on one side | 4701322 |
| Combined assignments | 61101907 |
| Choices after h contacts | 61263536 |
| Graphs passing the initial checks | 40858317 |
| Search nodes | 40890216 |
| Unresolved nodes | 0 |

There is no unresolved node. This excludes the eleven-ray
case and proves the theorem.
