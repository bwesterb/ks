# An axial quartic and one multiset of heights

This addresses the axial case of the rank-ten question after
[067i](../frame-cubics/067i-seven-listed-bases.md). Use a finite
family of real rays in dimension three, with T distinct required
orthonormal bases and all perpendicular pairs imposed. Let p be
a unit vector. The height of a ray here means the **square**
of its inner product with p, using a unit representative.

**Theorem, by hand.** Suppose the multiset of the three heights
is the same for every required basis. If the family is uncolourable
then there are **at least 79 rays and at least 39 required bases**.
For repeated heights there is a colouring at every order.

Consequently, suppose only that

    Σ_{u in B} (p·u)⁴ = K                                      (1)

is the same for every required basis B. Through 78 rays or 38
bases, an uncolourable family must use at least two different
height multisets. They have **no height in common**, and no
chain of shared rays can join bases in different multisets.
In particular (1) is impossible for a connected list of these
sizes, using connectivity by shared rays.

Indeed, three heights have sum 1 and sum of squares K.
Any one of the three then determines the sum and product of
the remaining two, hence their unordered pair. This propagation
was also observed in [question 35](../../for-math-model/012-sixteen-of-the-forty.md).
The point here is an angle choice that still works when
selecting the largest height fails.

## 1. Arcs for the basis slots

We can discard rays in no required basis. Write a ≤ b ≤ c
for the common heights. When c > 1/2 choose all rays of
height c. If a = 0 the only remaining case is b = c = 1/2.
At height 1/2 the only possible perpendicular neighbour of
the same height has the opposite horizontal direction, so
choose one out of each such pair.

Thus take positive heights and c ≤ 1/2. Orient the rays
towards p and take their horizontal azimuths on a circle
of length 2π. All projections are nonzero. The smaller
azimuthal distance of perpendicular rays at heights x,y is

    δ(x,y) = acos(−√(xy/((1−x)(1−y)))).

In a basis these distances are all strictly between π/2 and π.
They are the three successive gaps around the circle. Indeed
the three points cannot fit in a semicircle since every pair
has distance greater than π/2.

For a slot at height x with mates at heights y,z define

    W(x) = π − δ(y,z) = atan √(x/(yz)).                         (2)

These half-widths are well defined even at repeated heights.
They sum to π on the basis and W(x)+W(y) = δ(x,y).
The open arcs centred at the three azimuths with these
half-widths therefore partition the circle up to endpoints.

Take one angle outside all endpoints and select every ray
whose arc contains it. Every required basis is hit exactly
once. We must still address perpendicular pairs outside
these bases.

## 2. Only the middle can cause a conflict

Perpendicular rays with heights from two different slots
always have disjoint arcs by (2), even if not in a common
required basis. Two rays at the same height x have disjoint
arcs precisely when

    2W(x) ≤ δ(x,x)
    ⇔ (yz−x)/(yz+x) ≥ −x/(1−x)
    ⇔ yz ≥ x(1−2x)
    ⇔ (x−y)(x−z) ≥ 0.

Here y,z are the two other entries of the multiset.
Thus all pairs work for repeated heights. For a < b < c
only two rays both of height b can conflict. The open arcs
of such a perpendicular pair intersect in a single interval
of length

    D = 2W(b) − δ(b,b).

The second way around the circle gives no intersection
since each half-width is below π/2.

## 3. At least 39 overlapping pairs

For the middle height we have the bounds

    1/4 ≤ b < 1/2,       ac = (1−b−c)c ≥ (1−2b)/4.

Indeed a+b ≥ 1/2 and c ≥ (1−b)/2, so the product on the
left is smallest at c = 1/2. Consequently

    W(b) ≤ atan(2√b/√(1−2b)),
    δ(b,b)/2 = atan(1/√(1−2b)).

Put x = 2√b in [1,√2). Then

    tan(D/2) ≤ (x−1)√(1−x²/2)/(1+x−x²/2) < 0.082.

For the last inequality the derivative of the square of
the middle expression is

    4(x−1)(x³+2x²+2x−8)/(x²−2x−2)³.

The cubic increases through zero between 1.285 and 1.286.
At the maximum use 0.286 for x−1, 1.285 in the square root
and 1.286 in the denominator to obtain the strict bound by
squaring. Hence D < 0.164, with 38D < 2π.

If the system is uncolourable these intervals cover the
circle up to finitely many endpoints. At least 39
perpendicular pairs at height b are necessary. Each ray
there has at most two such neighbours, one in each azimuthal
direction at distance δ(b,b). This requires at least
39 middle rays. Each is in a required basis, and each
required basis has just one middle ray. Thus T ≥ 39.

Finally each ray of height a or c can occur at most twice.
There are at most two possible middle neighbours by the
prescribed azimuthal distance, and a perpendicular pair
determines its basis. Each extreme height therefore takes
at least ⌈T/2⌉ rays. The total is at least 39+20+20 = 79.

## 4. Scope for the quartic matrix

Write A(B) = Σ_{u in B} u⊗u⊗u⊗u. The proposed rank-ten
matrix has entries ⟨A(B),A(C)⟩. Condition (1) is the
particular annihilator q(x) = (p·x)⁴ − (K/3)|x|⁴.
The theorem concerns this class. For an arbitrary missing
quartic the azimuthal half-width in (2) may depend on the
basis through a ray. Even in the axial case, two rays from
different height multisets can conflict. A bound for several
multisets needs to charge these cross pairs.
