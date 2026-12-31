# The two moving bases in a matching partition need at most one square root

Use the exceptional partition of
[072c](../rigid-pieces/072c-splitting-rigid-pieces.md) in a
**minimum-cardinality** uncolourable real system. Keep
the large group fixed. Suppose its rays are defined over
a real subfield K, using a positive definite metric over K.
Write p,q,s,t for the four forced ones at the boundary.
Use the notation of [057zzq](057zzq-four-angles.md) for
the two small bases

    (x,u,v),          (y,w,z),

with x ⟂ y and p ⟂ u, q ⟂ v, s ⟂ w, t ⟂ z.

**Theorem, hand proof.** A binary quartic over K decides
exactly which directions x occur in such a placement.
There are at most two isolated placements, each defined
over an extension of K of degree at most two. Every
non-isolated placement can be approximated arbitrarily
closely by placements defined over extensions of K of
degree at most two, keeping the large group fixed.

The extension may depend on the placement. In particular
if **any** partition of this kind works, there is a minimum
system with the same prescribed incidences using at most
one square root beyond the field of the large group. Among
non-isolated placements, those with all three members
of the first basis over K are dense. The result uses no count of
rays or bases in the large group.

## 1. Two conics

Use arbitrary representatives over K. Orient p,q so
p · q > 0 and similarly for s,t. This is possible since
the four are forced ones in a colourable system. For
vectors h define the self-adjoint operator A by

    Ah = ((p · h)q + (q · h)p)/2 − (p · q)h.

Define B in the same way using s,t. Both have one
positive and two negative eigenvalues. For instance
with unit representatives for p,q the eigenvalues on
p+q, p−q and the perpendicular to their span are

    (1−p · q)/2,     −(1+p · q)/2,     −p · q.

Before imposing x ⟂ y, the prescriptions on the
first basis are equivalent to

    x · Ax = 0.

Indeed the projections of p,q into x⊥ must be
perpendicular, and this condition suffices. They give
the lines v,u respectively, with either line determined
by the other if one projection vanishes. The second
basis has the analogous conic y · By = 0.

Any choice of real bases satisfying the prescriptions,
even if it introduced a coincidence with an old ray or
another new ray, would be uncolourable after adjoining
them to the large group. All four slots u,v,w,z are
blocked, leaving a conflict at x,y. **Every coincidence
is thus impossible by minimal cardinality.** In particular
x is never p or q, and y is never s or t.

## 2. A quartic in the first parameter

For a fixed x on the first conic, the second conic meets
x⊥ exactly when

    x · B⁻¹x ≤ 0.

In an orthonormal basis with first vector along x, the
determinant of the restriction of the form to x⊥ is
det(B) times (x · B⁻¹x)/(x · x). Here det(B) is positive
and the restriction has at least one negative direction.
There are two choices of y at strict inequality. At
equality the only choice is the line of B⁻¹x.

The first conic has the K-point p. Parametrize by
lines through p using a complement to p with basis
h₀,h₁ over K. Put H = a h₀ + b h₁ and

    X(a,b) = (H · AH)p − 2(p · AH)H.

This is the second point of the line, including p again
at its tangent. It never vanishes for a real projective
parameter [a:b], since otherwise the whole line would
lie on a nonsingular conic. It parametrizes the conic
once. The desired binary quartic is

    D(a,b) = X(a,b) · B⁻¹X(a,b).

Thus D ≤ 0 is necessary and sufficient. The quartic
is strictly positive at the parameters of p and q by
the no-coincidence observation. In particular it cannot
vanish identically.

## 3. What the roots imply

Each isolated placement needs an isolated parameter with
D = 0. For D < 0 the two roots for y in the moving
plane x⊥ are locally continuous and distinct. At an
endpoint of such an arc both converge to the unique
double solution, by compactness. In all cases the other
four slots follow continuously by projection.

An isolated parameter is a multiple root of a nonzero
quartic. There are at most two, and each generates an
extension of K of degree at most two since the square
of its minimal polynomial divides the quartic in an
affine chart. The formula y = B⁻¹x and the projections
then give all the other directions over that same field.

For D < 0 take nearby parameters in K. Then x,u,v are
over K. The two remaining choices of y solve a binary
quadratic over K and w,z follow by projection. This
gives the claimed density, also at endpoints.

Every required edge remains present. Near the original
placement additional unwanted perpendicularities are
avoided by openness, since there are finitely many
pairs. The argument permits arbitrary new edges when
only the prescribed incidences matter.
