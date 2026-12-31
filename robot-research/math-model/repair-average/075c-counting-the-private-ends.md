# Private rays and three more bases for failed repairs

Use a finite real KS family and a list of required bases in
dimension three. Take an independent selection S missing just
one listed basis F. Suppose S can be oriented so that all
mutual dot products are positive, as holds on any island.
Use a shortest path of [075](075-repairs-by-projection.md)
at each axis, of lengths k₁,k₂,k₃. Write K for their sum,
t for the number of listed bases disjoint from F, and
call a ray private if it belongs to exactly one listed basis.

**Hand theorem.** The paths use K different bases disjoint
from F. In addition,

    t ≥ K+3.

The kᵢ−1 links between consecutive steps at axis i give
**K−3 disjoint extra pairs of private interior rays** in
total. Each of these 2K−6 rays has exactly one selected
neighbour. Each pair is the middle edge of a pentagon
through the corresponding axis.

Thus if there is no one-step obstruction anywhere on F,
at least **nine bases are disjoint from F** and the three
pentagons use at least six private interior rays. At twelve
bases a missed basis with all three axes shared must have
a one-step obstruction. At two shared axes and no one-step
obstruction all paths have length two, t = 9 and the
octant patterns are those of §2.

## 1. Why the contacts use private rays

In coordinates of F, a side is a disjoint basis containing
a non-axis plane ray. It has only one, with two interior
mates. Every basis of a path is such a side. By 075 §2
the paths have no repeated basis and different axes use
disjoint lists.

For two successive bases on the path through x, use
notation (y,P,Q) and (y′,P′,Q′) with P perpendicular to
Q′. No retained ray can block P because this would end
a shorter path. Likewise no retained ray can block Q′
because this would start a shorter path. Of the dropped
rays only y can block P. Indeed it is the unique common
normal to P and x. Similarly only y′ blocks Q′.

Thus both P and Q′ have just one selected neighbour.
A further listed basis through either would have to be
hit by a different selected neighbour, impossible.
So both are private. The pair is extra relative to the
list, in particular geometrically extra when all geometric
bases are required. The pentagon is

    x, y, P, Q′, y′, x.

Distinct links use distinct rays since the two ends of
a step belong to different links, if both are used.

## 2. Three more bases by signs

All selected plane rays are in the three blocking groups.
Each group is nonempty by 075. In each coordinate, rays
from the two groups using that coordinate have positive
product in that coordinate alone. Reflect axes so that
**all selected plane rays have both entries positive**.
Thus all K sides of the paths have positive normals,
meaning that the two nonzero entries have positive product.

Use [056 §3](../base-types/056-six-after-deleting-a-basis.md).
Write 0 for the projective octant with equal signs, and i for
the octant with the ith sign different. Let N be the set
of indices whose coordinate plane has a negative side normal.
Put v = |N| and let g count triples of interiors. These
triples miss exactly one octant each.

For clarity, if octant i is present in every interior triple,
select all non-axis rays in its closure. This meets every
basis except F. To check a side, either its normal is
selected, or the two interiors have the required signs in
the two coordinates of that plane and differ in the third.
One of the two interiors then belongs to the octant. If a
coordinate plane has no side normal selected, insert its
perpendicular axis and drop all selected rays in that plane.
Only bases through that axis could thereby lose their one.
This gives a colouring, impossible.

For i ≠ 0, the sides selected by their normals in the two
planes other than i must have **negative** normals. Thus
at most binomial(v,2) of the three nonzero octants can be
present in every interior triple. Consequently

    g ≥ 3 − binomial(v,2),
    t ≥ K + v + g ≥ K + 3.

For equality either v = 0 and three interior triples omit
octants 1,2,3 respectively, or v = 3 and there are no
interior triples. The latter case has exactly one negative
side at each index. In both cases every positive side is
used. Finally, two shared axes give t ≤ 9 at twelve bases,
three shared axes give t ≤ 8, proving the claims.
