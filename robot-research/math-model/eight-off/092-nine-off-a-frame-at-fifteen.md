# Nine bases survive deleting a frame at fifteen bases and above

**Theorem, computer-assisted.** Let a ray-critical KS family of N ≤ 30
distinct real rays in dimension three have T ≥ 15 geometric bases.
Impose all its geometric constraints. **At least nine bases avoid
any given orthogonal frame** F, even when some axes of F are absent.
Here a basis avoids F if it has no ray in common with F.

Write r(x) for the number of geometric bases containing x, with zero
for absent rays. Then

    Σ over F of r(x) ≤ T−9 + 2[F present],
    Σ over the family of r(x)² ≤ T(T−7),
    r(x) + r(y) ≤ T−8 for perpendicular x,y.

Indeed a basis distinct from F meets F at most once. Sum the first
bound over the T bases to get the second. For the third, if the
common perpendicular is absent the sum is even at most T−9.

At T = 15 all multiplicities are at most four by
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md).
Thus all fourfold rays are pairwise nonorthogonal, and there are at
most three of them since they use disjoint lists of four bases.
A perpendicular threefold and fourfold ray require a private common
perpendicular. More generally, for a present basis the sum of its
three multiplicities is also at most nine by the count below.

## 1. Reduction to two cases

By [057zj](../large-stars/057zj-eight-off-frame.md) at least eight
bases avoid F. Suppose exactly eight do. Write r₁ ≥ r₂ ≥ r₃ for
the axis multiplicities, dᵢ for perpendicular degrees. Every ray
is in a basis by criticality. At least two axes are present since
r₁ ≤ T−10 by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).

At least fifteen rays are interior, having no zero coordinate in F,
by [047f](../interior/047f-fourteen-interiors.md).

* If the third axis is absent, r₁+r₂ = T−8. The first two axes
  have disjoint neighbourhoods, each includes the other as an extra
  neighbour. Thus N ≥ 15 + d₁+d₂ ≥ 17 + 2(T−8) ≥ 31.
* If F is present, Σrᵢ = T−6. Exactly Σdᵢ−3 rays have a zero
  coordinate, so N ≥ 12 + 2Σrᵢ = 2T. This leaves T = 15, N = 30,
  exactly fifteen interiors, and dᵢ = 2rᵢ for all three axes.

In particular no axis can be private. Such an axis with just its
two mates as neighbours could always be restored to complete its
basis. With Σrᵢ = 9 and r₁ ≤ 4 this leaves **432** and **333**.
Everything above T = 15 follows by counting alone given the
previous results.

## 2. Encoding eight bases off a frame

Here are details also covering lower T for reuse. Assume exactly eight
bases avoid F, with either three present axes or just the first two.
Put b = 1 or 0 respectively. Plane i means the plane perpendicular to
axis i. Its non-axis rays will be called normals of label i.

The bases meeting F give rᵢ−b old pairs of normals in each plane
of a present axis. Every other normal is free and occurs in a basis
avoiding F. At T = 15 equality in the count leaves no free normals.
A basis avoiding F is either entirely interior or a side with one
normal and two interiors, as in 057zj §2. Let sᵢ count sides of label i.
Exactly 8−sᵢ bases contain no ray perpendicular to axis i. Thus
**sᵢ ≤ 2** by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
At a private axis at least one side is needed for an extra neighbour.
With an absent third axis, a present axis of multiplicity T−10 also
requires a side. Otherwise all its mates are private and it has only
one extra neighbour, which is impossible by §4.

Let h be the number of distinct free normals, m the number of
interiors and p the number of interior occurrences beyond the first.

    m = N − 2Σrᵢ + 3 − h     if b = 1,
    m = N − 2Σrᵢ − 2 − h     if b = 0,
    p = 24 − Σsᵢ − m.

Use m ≥ 15 and 0 ≤ p ≤ 9. Use the four projective octants and
the sign test of [056n §2](../base-types/056n-two-threefold-rays.md).
An interior basis has a word of three distinct octants. A side in
plane i has word 0i or its complementary pair. This word specifies
the sign of the normal, hence the member of an old pair. A free
normal used twice must have the same sign both times.

For a present frame any octant common to all interior words must be
missed by a side of **each** label. With the third axis absent, all
four possible interior words are required, by the
[frame lemma](../../notebook/23-sharper-rules.md).

## 3. Symmetries and repeated interiors

[The word generator](eight.py) records the side words, old or free
status, and whether two sides in one plane use the same old pair or
the same free normal. This suffices since a plane has at most two
sides. Old pair names and free normal names within a plane are
interchangeable within their respective classes.

Reduce first by permutations of equal multiplicity axes and changes
of signs. On octants these act by the same permutation of 1,2,3
followed by exclusive-or with one of 0,1,2,3. Keep the least side
signature, then the least sorted list of interior words under the
remaining transformations. For each transformation preserving both
objects, allow every matching of rows with the same transformed word
and old or free status. Each matching preserves equality of pair or
normal names since there are at most two rows per plane.

[The incidence generator](eight.cpp) identifies slots of a common
octant in any subset of at least two rows. A block of d rows costs
d−1 out of p. Enforce the following conditions.

* The same slot cannot be used twice. Two sides in the same plane
  cannot share an interior, since its normal in that plane is unique.
* Use d ≤ min(T−10,T−6−r₁) by 056ay and
  [057zg](../azimuth-order/057zg-two-ray-multiplicities.md).
  Also d ≤ 5−sᵢ + [the block meets a side of label i] by
  [051l](../connectivity/051l-quadrant-switches.md) applied to
  the 8−sᵢ untouched bases at each axis. For an absent axis adjoin
  it first. No additional basis is untouched.
* Join rows sharing a normal or an already identified interior.
  Before inserting a new block, every two of its rows must be at
  distance greater than three. This is the shortest path argument
  of 057zj §3. Distances one, two, three would respectively repeat
  a basis pair, force coincident bases, or make a square of rays.

Generate blocks in increasing order and keep a prefix if its sorted
list is no larger than any sorted image. A strictly smaller image
of a prefix stays smaller on extension, since all newly appended
blocks in the original list are larger. The program composes all
the row transformations with the inverse of the first one to have
the identity first. Unused slots receive distinct interiors.

## 4. Extra perpendicularities

Use all the basis pairs, all perpendicularities at present axes,
and no unintended triangles or squares. Perpendicular plane normals
have the same label. If that axis is present, this perpendicularity
has already been included in its old pairs. At a missing third axis
there are at most two normals of that label. If there are two of
opposite signs, allow their perpendicularity in a second copy of the
record (kind 9). The other possible extra pairs are two interiors
of distinct octants, or an interior and a normal of compatible sign.

Use the bounds of [057zj §4](../large-stars/057zj-eight-off-frame.md),
with the following details.

* For a ray x reserve one extra neighbour if x is private or has at
  most one shared mate. If r(x) = T−10 and **all** its mates are
  private, reserve two. Indeed, removing x and all its mates leaves
  exactly ten bases on at most N−1−2r(x) ≤ 25 rays. If x had at
  most one extra neighbour give that neighbour zero by
  [089](../ten-bases/089-no-forced-one-on-25.md), then restore x
  at one and its mates at zero. The test in the old program for
  multiplicity T−9 never fires.
* Count k(x) as the sum of r(y)−1 over all mates plus r(y) over
  all extra neighbours. Include one unit per outstanding reservation.
  Require r(x)+k(x) ≤ T−6, and k(x)+k(y) ≤ T−4 on each extra pair.
  In each basis use degree sum at most N−12 and multiplicity sum
  at most T−6. Apply Rule B as in
  [056v §4](../base-types/056v-two-nonorthogonal-high-stars.md).
* Keep the signed log order test of
  [047d](../interior/047d-orders-of-signed-log-ratios.md) and
  the projection groups of 051l. Count up to **five** occurrences
  of an interior in the untouched bases. Five suffices since
  8−sᵢ ≤ 8. This includes the case where there is no side at
  the axis.

[The driver](run.py) builds on
[seven_contacts.py](../large-stars/seven_contacts.py).
[The branching step](choices.hpp) searches afresh for a short
list of extra pairs that must contain a new edge.

* A ray needing a further a neighbours with b admissible pairs
  requires at least one of any b−a+1 of those pairs. If b < a
  this branch is impossible.
* Find an independent selection meeting the bases in the current
  graph. A completion must introduce at least one extra pair among
  the selected rays. The search tries to minimise the number of
  such pairs, discarding partial selections on which that count
  already ties the best list size. An independent selection with
  zero admissible pairs kills the branch.

Branch on each member of the chosen list in turn, forbidding the
previous members. If neither source gives a list, pass the graph to
the interval test. Neither run below needed this last step.

## 5. Reproduction

From this directory, in Bash with Python 3 and a C++20 compiler,

~~~bash
set -eo pipefail
w=$(mktemp -d)
python3 -B run.py "$w" 15
for key in 43230 33330
do
    python3 -B eight.py "$key" | "$w/eight" "$key" stream | "$w/run15"
done
~~~

The five digits give the three multiplicities and N. The generator
counts words after the symmetry tests and records after the initial
incidence and degree tests. Rows count search nodes at which a
nonempty list is branched on.

| Key | Words | Records | Nodes | Rows | Interval tests | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|
| 43230 | 340 | 45,107,835 | 184,645,769 | 111,378,492 | 0 | 0 |
| 33330 | 107 | 8,478,158 | 64,147,686 | 41,692,674 | 0 | 0 |
