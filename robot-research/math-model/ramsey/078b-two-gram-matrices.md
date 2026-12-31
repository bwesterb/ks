# Multiplying the Gram matrices of two positions

Take corresponding unit representatives xᵢ and yᵢ in two positions
of one labelled system. Form the matrix

    Kᵢⱼ = (xᵢ·xⱼ)(yᵢ·yⱼ).

Let J be the all-ones matrix. The following is an application of
the two copies in [078](078-a-ramsey-test-for-the-angle-field.md).
It uses neither Ramsey theory nor a field hypothesis.

**Local theorem.** Fix a ray-critical uncolourable real system X
through order 31. Make the same additions as in 078, completing one
extra right angle at each private ray. Use one unit vector per label.
If distinct constructions happen to give the same completion,
retain both labels in case they separate. Fix this first placement.
For **every sufficiently
nearby noncongruent placement** preserving the prescribed right
angles, with signs chosen by continuity,

    rank K = 9,         rank(K + J) = 10.                           (1)

These are the largest possible ranks. At the original position both
ranks are six. Nearness here is relative to the fixed position.
This version needs no regularity of the space of placements and
allows singular starting points.

The use of order 31 is confined to the connectivity conclusion of
[051](../connectivity/051-cuts-and-types.md). The other outside
ingredient is finiteness of the relative placement with three
contacts, [072](../rigid-pieces/072-three-contacts.md).

## 1. Mixed products

K is the Gram matrix of the nine-entry rows xᵢ yᵢᵀ with the
Frobenius inner product. Adding J appends a constant coordinate.
Thus failure of (1) is equivalent to the existence of a pair
(A,c), a real 3 by 3 matrix and a scalar, not both zero, with

    xᵢᵀ A yᵢ = c                  for every label i.                (2)

At the original position the rows are symmetric, and the constant
coordinate is their trace. They span the symmetric matrices.
Indeed a quadratic form vanishing on all the original rays vanishes
on each coordinate plane in a basis. For each axis there are the
two mates and a third neighbour in the plane, so the binary
restriction has at least three distinct projective zeros.

## 2. Comparing two bases through an axis

For each original basis B write Q_B for the rotation taking the three
original unit vectors to their partners. Near the initial placement
the oriented determinants have the same sign. The diagonal of A Q_B
in B is constant c by (2).

Choose an axis of B. There is a second basis through it among the
bases used. Write u,v for its two other neighbours in B, and u′,v′
for their images. In the planes spanned by u,v and u′,v′, the other
pair of the second basis makes angles α and β in the two positions,
with β near α. We may choose signs of the second pair consistently
on both sides so that it has columns

    (cos α, sin α),   (−sin α, cos α)

and similarly for β. Signs of entire corresponding pairs in (2)
can always be switched. Put s = uᵀ A v′ and t = vᵀ A u′.
Subtract the two equalities (2) for the second pair. The diagonal
terms cancel and give

    (s+t) sin(α+β) = 0.

The two bases were different, so sin(2α) ≠ 0. For nearby positions
we conclude s+t = 0. Doing this at each axis gives

    A Q_B = c I + [a_B]×,                                       (3)

where [a]× denotes cross product by a. Multiplying by the transpose,

    A Aᵀ = (c²+|a_B|²) I − a_B a_Bᵀ.

Taking traces shows that all |a_B| are equal. Hence a_B = ±a
for one fixed vector a.

For each sign the rotation Q_B is uniquely determined. Indeed A
has rank at least two by (3), and a rotation fixing two independent
vectors is the identity. If c = 0, opposite signs force the two
rotations to differ by a half turn, since they act oppositely on
the row space of A. This is impossible near the initial placement.
In all cases there are at most two rotations.

## 3. Two rotations cannot accumulate

Suppose noncongruent examples satisfying (2) approach the initial
position. Pass to a subsequence with the same partition of bases
into the two rotations. Undo the first rotation. Every original ray
is fixed or moves by the second rotation R, tending to identity.
If both apply we may assign the ray to either side. Use a fixed such
assignment. Noncongruence requires both sides.

If the crossing edges form a matching, there are at least three.
Indeed deleting one vertex in the graph leaves it connected and
bridgeless by 051. A matching cut of size one or two would contradict
this after deleting a crossing endpoint, since both sides have at
least two vertices by minimum degree three. Apply 072 to three of
the crossing edges. Only finitely many relative rotations allow
distinct rays, so R cannot approach identity through distinct
nonidentity rotations.

Otherwise an endpoint h has two neighbours on the other side.
These two determine its common normal. Thus R fixes the ray h,
and by nearness it is a rotation about h. By 051 there is a crossing
edge xy avoiding h. For infinitely many angles θ tending to zero,

    x·R_θ y = sin θ x·(h × y) + (1−cos θ)(x·h)(y·h) = 0

using unit h and ordering the ends suitably. Both coefficients must
vanish. This puts h in span(x,y) and perpendicular to one of them.
It equals the other ray, a contradiction. This proves (1).

## 4. The order of vanishing in a motion

Let a C² motion have signed Gram derivative of rank six at time zero.
The rank condition holds on a dense open set of times for a
nonconstant analytic motion by
[072b](../rigid-pieces/072b-six-derivative-directions.md).
Set xᵢ = xᵢ(0), vᵢ = xᵢ′(0). For the augmented list, the following
ten columns are linearly independent:

    (xᵢ xᵢᵀ)ᵢ       six symmetric entries,
    (xᵢ × vᵢ)ᵢ     three entries,
    (|vᵢ|²)ᵢ         one entry.                                   (4)

Independence of the last column from the preceding ones is exactly
078 §§1–2. Here is the rest. Suppose

    b·(x × v) = xᵀ H x

on the list, H symmetric. Write v = ω_B × x on each original or
completed basis. Summing gives 2 b·ω_B = tr H. Thus for x in B,

    xᵀ ((tr H/2) I − H) x = (b·x)(ω_B·x).

As in 078 §2 the right-hand quadratic agrees on a common axis's
perpendicular plane for the two bases through it. Three directions
there imply equality on the whole plane. Using all three planes
of each original B gives

    (tr H/2) I − H = (b ω_Bᵀ + ω_B bᵀ)/2.

For b ≠ 0 the right side determines ω_B uniquely, as multiplication
by b shows. Thus the whole derivative is a common rotation, impossible.
For b = 0 taking traces and then using the identity gives H = 0.

Choose ten labels I giving an invertible submatrix in (4). Use their
positions at times 0 and h in K. Then

    det (K + J)[I,I] = C h¹⁰ + o(h¹⁰),             C > 0.

Indeed in the ten-column row matrix of §1 replace the nine entries
of xᵢ xᵢ(h)ᵀ by the six symmetric and three skew coordinates. Replace
the constant column by one minus the trace. Divide the three skew
columns by h and the new final column by h². Their limits are
equivalent up to invertible constant changes to (4), since
1−xᵢ·xᵢ(h) = |xᵢ−xᵢ(h)|²/2. The determinant of the row matrix
has order five. Its square is the Gram determinant in the claim,
up to the constant change of coordinates.
