# Two placements at any distance, with one bisector per comparison

Here is a version of [078b](078b-two-gram-matrices.md) for arbitrarily
far apart positions. It has no size bound, graph enumeration, field
or motion hypothesis. The added observations use **bisectors**.

Let a finite labelled family of distinct real rays in three-space
be covered by perpendicular triples. Assume its perpendicularity
graph is connected and stays connected after deleting any one ray.
Take another placement preserving the prescribed perpendicularities.

For a simple version, choose unit representatives xᵢ,yᵢ so that each
basis has the same oriented determinant in the two placements.
This is automatic for sufficiently close placements. Use the paired
rows (xᵢ,yᵢ), and for each edge ij also the row

    ((xᵢ+xⱼ)/√2, (yᵢ+yⱼ)/√2).

**Theorem.** If the two placements are not congruent as labelled
ray systems, the two Gram matrices of the enlarged lists satisfy

    rank(G₁ ∘ G₂) = 9,        rank(J + G₁ ∘ G₂) = 10

where ∘ multiplies corresponding entries and J is all ones.
One can also dispense with the orientation assumption as below.

## Proof

Otherwise there is a matrix A and scalar c, not both zero, with
xᵀ A y = c on all the paired rows. On each basis B write Q_B for
the rotation carrying its three unit vectors to their partners.
The diagonal entries of A Q_B in B are all c. Applying the same
test to the three bisectors gives zero symmetric off-diagonals.
As in 078b §2 we get

    A Q_B = c I + ε_B [a]×,        ε_B ∈ {1,−1},

for one vector a, with at most one rotation per sign. One rotation
would give congruence, so a is nonzero and both signs occur.

The relative rotation between the two signs is a nonidentity
rotation about the line of a. Indeed for c ≠ 0 this follows from

    Q₊ᵀ Q₋ = (c I + [a]×)⁻¹ (c I − [a]×).

For c = 0 the two rotations act oppositely on the rows of A,
so the relative rotation acts as minus identity on a⊥ by the
display for A Q_B. Its axis is again a.

Take perpendicular rays x,z from bases of opposite signs.
The bisector test says

    xᵀ (c I − [a]×) z + zᵀ (c I + [a]×) x = 0.

Thus a lies in their span. Also the two images are perpendicular.
For the relative rotation through angle θ and u = a/|a| this gives

    0 = (1−cos θ)(x·u)(z·u).

So one endpoint is the line of a. On the connected graph off that
one possible line the signs must agree, since no edge there can
join opposite signs. The two rotations agree on the axis itself.
All labelled rays therefore have congruent images, a contradiction.

## Independent choices of frame signs

Without assuming consistent orientations, first fix a sign for every
original x. For each basis separately choose signs on its image axes
so its frame map is a rotation. Include one row per incidence.
For every edge xz, include the paired bisector for **each** choice
of one incidence at x and one at z. Keep all labels even when two
original vectors are equal.

Now the proof applies verbatim to any two incidences on neighbouring
rays. Every vertex off the possible axis has a neighbour off that
axis, since it has two mates. Hence all incidences at a vertex off
the axis have the same sign ε_B. Connectivity again finishes.

## A many-parameter consequence

Use one sign per ray and the one-bisector-per-edge list. Suppose
we have d infinitesimal motions preserving the right angles, linearly
independent modulo common rotations. On the list write vⱼ(x) for
velocity in motion j, using the derivative of the bisector formula
on the extra labels. Then the following **6+3d** columns are linearly
independent,

    xxᵀ,          x × v₁(x), …, x × v_d(x),

where xxᵀ uses six symmetric coordinates. Indeed suppose

    xᵀ H x = Σⱼ bⱼ·(x × vⱼ(x))

with H symmetric. Complete every perpendicular pair to a virtual
basis if necessary, differentiating its common normal. Let Ω_B
have the d angular velocities as columns, and write L for the
matrix with columns bⱼ. For an original basis B the three axes
and three bisectors imply the identity of quadratic forms

    H = tr(Ω_B Lᵀ) I − (Ω_B Lᵀ + L Ω_Bᵀ)/2.                       (1)

Thus the symmetric part of Ω_B Lᵀ is fixed across original bases.

For a virtual basis W at an original pair x,z let S be the common
symmetric part just found. Since x belongs to an original basis,
the angular velocities on W differ from those of that basis by
multiples of x. Hence the symmetric part of Ω_W Lᵀ differs from
S by a quadratic form vanishing on x⊥. By the same argument
it vanishes on z⊥ too. The difference must be a multiple of
(x·u)(z·u) as a function of u. This has trace zero, since
x ⊥ z. The test at the bisector (x+z)/√2 therefore forces this
multiple to vanish. This proves (1) also at W without adding its
normal to the list.

Whenever B,C have a common ray, Ω_B−Ω_C has rank at most one.
The matrix (Ω_B−Ω_C)Lᵀ is skew by (1), hence zero. All bases
are linked using the virtual bases. It follows that Ω_B Lᵀ is
constant. Each row of L thus gives coefficients of a linear
combination of motions that is a common rotation. Independence
gives L = 0 and H = 0.

For d = 1, the additional squared-speed column is independent
as well, by 078 §5. This latter
statement only uses the linearized constraints on the given
velocity. It need not integrate to a motion.
