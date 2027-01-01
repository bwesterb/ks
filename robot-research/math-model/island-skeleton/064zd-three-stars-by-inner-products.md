# Three stars by inner products alone

Take three distinct pairwise nonorthogonal real rays in
dimension three with unit representatives A₁,A₂,A₃. The
centres in this note **span**. Write Pᵢ for perpendicular
projection onto Aᵢ⊥. As in
[064s](064s-widening-all-sectors.md), an independent
set of prescriptions meets all listed bases off the stars
and is disjoint from the centres. We want to drop the
centres and fill any number of bases at them.

There is an exact test for the **strict sector criterion**
of 064s, using only signs of inner products. There are no
eigenlines to compute. In the case where the centres can
be oriented with positive mutual inner products, it uses
at most **three projections in a row**. The result also
constructs a common invariant cone in ordinary space.

[064zf](064zf-three-projections-suffice.md) shortens the
bound to three projections for **both** signs and gives a sharp
example. The proof here provides the invariant cone and the
first reduction for that result.

## 1. Test

Write Hᵢ for the common normal of the other two centres,
and put Lᵢ = Pᵢ Hᵢ. Perform the following checks, in order.

1. Choose signs on H₁,H₂,H₃ so all their mutual inner
   products are strictly positive. If impossible, fail.
2. Orient each prescribed ray X to have strictly positive
   inner product with all six Hᵢ,Lᵢ. If impossible, fail.
3. For each ordered pair X,Y of prescribed rays, including
   equal rays, check

       Y · P_{iₛ} ⋯ P_{i₁} X > 0.                              (1)

   Use all words following either cyclic order of the three
   indices, starting anywhere. Use lengths from one up to

       3    if (A₁·A₂)(A₂·A₃)(A₃·A₁) > 0,
       6    otherwise.

   In particular the first case uses just all nonempty
   words **without repeating an index**.

All tests pass if and only if there are intervals of width
strictly below 90° in the three planes containing the common
normals and projected prescriptions, closed under projection
between planes. By 064s this suffices for a colouring.
Failure of the interval criterion alone does not imply
uncolourability.

In particular, for **empty prescriptions** the first check
alone is necessary and sufficient for these sectors. With
unit centre representatives the three signs to check are
the off-diagonal entries of the inverse Gram matrix G⁻¹,
up to sign changes at the vertices. Their product must be
strictly positive. Equivalently, writing gᵢⱼ = Aᵢ·Aⱼ, use
the three numbers gᵢₖ gⱼₖ − gᵢⱼ with i,j,k distinct.

## 2. Necessity and a common orientation

First take any number of centres, at least two. Given
invariant intervals, lift each to a closed arc of unit
vectors. Every two arcs have constant nonzero sign of
the inner products between them. Indeed one projects into
the other as rays, and the latter has width below 90°.
Write sᵢⱼ for that sign. The two lifts of the shared normal
in planes i,j differ by the sign sᵢⱼ. Taking their products
with a vector in any third arc gives

    sᵢₖ = sᵢⱼ sⱼₖ.

Consequently we can orient the arcs to make **all products
positive**. Projections between them now preserve orientation.
The orientation of a prescribed ray making its projection
positive in one arc works in every arc. In fact its inner
product with the shared normal has the same sign in either
plane, and is nonzero.

This proves necessity of all three checks. For the second,
Hᵢ and Lᵢ belong to the lifted cones of the arcs, so take
the prescribed ray's projection in the corresponding plane.
For (1) use the last plane in the word.

## 3. Six vectors suffice for an invariant cone

Assume the first check passes. Orient Aᵢ and rescale Hᵢ
positively so that Aᵢ·Hⱼ = δᵢⱼ. Thus Hᵢ·Hⱼ = (G⁻¹)ᵢⱼ.
In this orientation, G has either three negative
off-diagonal pairs or just one positive pair. Indeed

    gᵢⱼ < gᵢₖ gⱼₖ

by the cofactor formula. If g₁₂ > 0 the other two entries
have the same sign, and all three cannot be positive by
multiplication.

Let K be the cone of nonnegative combinations of Hᵢ,Lᵢ.
We claim that **K is invariant under every Pᵢ and any two
nonzero vectors of K have strictly positive product**. We
have Pᵢ Hⱼ = Hⱼ for j ≠ i and

    Lᵢ = −Σ_{j ≠ i} gᵢⱼ Hⱼ.

If all three overlaps are negative this proves both claims.
Otherwise put g₁₂ = p, g₁₃ = −q, g₂₃ = −r with p,q,r > 0
and p < qr. Then

    L₁ = q H₃ − p H₂,     L₂ = r H₃ − p H₁,
    L₃ = q H₁ + r H₂,
    P₂ L₁ = (q−pr) H₃ + p² H₁,
    P₃ L₁ = q² H₁ + (qr−p) H₂.

The last two expressions are positive combinations.
Exchanging 1,2 proves invariance for L₂ as well.
Every Hⱼ has positive product with Lᵢ, by projection if
j ≠ i and by Hᵢ·Lᵢ = |Lᵢ|² otherwise. Finally
L₁·L₂ = (P₂ L₁)·H₂ > 0. This proves the claim. In
particular no Pᵢ kills a nonzero vector of K, since in
its plane there are two Hⱼ with positive products against
the whole cone.


## 4. Why long words add no tests

Let K* be the closed dual cone of vectors having nonnegative
product with K. Projection is self-adjoint, so K* is invariant
too. Write Kᵢ,Dᵢ for the sections of K,K* by Aᵢ⊥. As
intervals of oriented directions these are nested,

    Kᵢ ⊂ interior Dᵢ.

Indeed Kᵢ contains two distinct Hⱼ, so Dᵢ lies in an arc
of width strictly below 180°. Strict containment follows
from positivity in K. The second test places every Pᵢ X
inside Dᵢ. Here and below interior for such a cone is in
its own plane.

Consider any sequence of projections starting and ending
in plane i, with positive determinant on that plane.
The resulting map T is increasing on the directions in
Dᵢ. It takes both intervals into themselves. Consequently

    T x belongs to the cone spanned by x and Kᵢ     (x in Dᵢ).  (2)

To verify this choose a slope chart on Dᵢ, writing
[d,e] for Dᵢ and [a,b] for Kᵢ, with d < a < b < e.
The slope map is fractional linear with denominator of
constant sign on [d,e]. Thus F(t) = T(t)−t in this
chart is either convex or concave. We have

    F(d), F(a) ≥ 0,       F(b), F(e) ≤ 0.

If F is concave it is nonnegative on [d,a]. If convex
the secant from a to b gives the same conclusion by
extrapolation. Likewise F ≤ 0 on [b,e]. Monotonicity
of T now gives (2).

Projection from plane i to plane j is invertible and has
signed determinant gᵢⱼ in orientations given by Aᵢ,Aⱼ.
This follows by projecting an oriented unit parallelogram.
Thus immediate returns have positive determinant. One
cyclic turn has positive determinant in the first case
of §1, and two turns do in either case.

After the first projection of X, remove repeated consecutive
indices. Each return i,j,i can be shortened by (2). More
precisely its output is in the cone of its input and Kᵢ.
Applying the rest of the word preserves this containment
with the shortened word and K in the final plane. Without
immediate returns a path on three planes proceeds cyclically.
Any word longer than the stated bound therefore also has
a positive-determinant return. By induction **every arrival
lies in the cone of short arrivals in its plane and Kᵢ**.

## 5. Width

In each plane i take the cone spanned by Kᵢ and the short
arrivals there. It is invariant as a family by §4. Every
arrival has strictly positive product with K away from zero,
by the second test, self-adjointness and §3.

Two short arrivals have strictly positive product too.
Move the projections on one side of the product to the
other in reverse order. We get (1) with a possibly longer
word. By §4 the vector on the right is a nonzero nonnegative
combination of short arrivals and vectors in K. Its product
with Y is positive by the second and third checks. This
also follows for any two arrivals in different planes.

Each Kᵢ = Pᵢ K is finitely generated. Thus each final cone
has width strictly below 90°, as required. This completes
the equivalence.


## 6. Four centres already differ

Take

    A = (1,−2,−2),   B = (0,1,−2),   C = (1,−1,−1),   D = (1,−1,0).

All centres are pairwise nonorthogonal. In the order
AB,AC,AD,BC,BD,CD choose the six common normals

    (6,2,1), (0,1,−1), (2,2,−1), (3,2,1), (2,2,1), (1,1,0).

Their products are all strictly positive. Yet the projections
of the AC normal to B⊥ and D⊥ give (0,2,1) and (1,1,−2)
up to positive scale. These are perpendicular. Thus even
with empty prescriptions the strict sector criterion fails.
The reduction to just the signs of the common normals in
the empty case is particular to three centres.
