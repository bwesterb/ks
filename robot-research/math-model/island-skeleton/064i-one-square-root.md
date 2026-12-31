# One square root for every deletion at minimum multiplicity

Keep the notation and hypotheses of
[064h](064h-a-small-field-without-a-cap.md). Take a ray-critical
uncolourable set X of at most 31 real rays. Let F be the field
of squared cosines of X, and L the corresponding field of an
independent set S.

**Theorem.** Delete any ray v of minimum basis multiplicity and
take S to be the selected rays of **any** colouring after deletion.
Then

    [F:L] ≤ 2.

If there are no private rays, **F = L**. The degree bound also
holds for any S missing just one geometric basis B. In that case
**F = L if S generates and B has even one axis with a unique
blocker**. No sign hypothesis on S and no bound on the number
of bases is needed. This improves the two-root conclusion in
064h. We keep its proofs of reconstruction and of the six-ray
case.

There is an exact test. Let E add to L the signed products of
three unit dot products around triangles in S.

* If S generates X by common perpendiculars, F = E. Checking
  whether E = L uses just the square classes of
  c(x,y)c(y,z)c(z,x) for x,y,z in S.
* Otherwise exactly one basis B is missed and each axis has
  a single blocker. Now **E = L**. Compute Δ by (2)–(3) of
  064h in any L-basis of the first blocker's plane. Then
  **F = L(√Δ)**. For linearly independent blockers one can
  replace Δ by (1−p−q−r)²−4pqr for their three squared cosines.

## 1. Where a missing sign would put S

Use a met basis with both leaves blocked by other selected
rays, giving the triple s,a,b of 064h (1). Such a triple exists
both in the case without private rays and whenever a missed
basis has an axis with a single blocker in the one-failure case.
Scale as in [064b §1](064b-the-field-from-an-island.md) to have

    |s| = 1,      a = s + A,      b = s + B′,

where s,A,B′ are nonzero and mutually perpendicular, with
α = |A|², β = |B′|² in L. Put

    U = s − A/α − B′/β,       P = A − B′.

Then U and P are perpendicular. For any ray of S take
the representative Y = s + xA + yB′ with s·Y = 1. Its squared
norm belongs to L, as do the squares of

    u = a·Y = 1+αx,       w = b·Y = 1+βy.

Expanding |Y|² gives u/α + w/β in L. Whenever this is
nonzero, dividing the difference of the two known squares
by the sum gives u/α − w/β as well, hence x,y in L.

Suppose **E ≠ L**. Some Y lacks these coordinates over L.
It therefore has form

    Y = U + tP,        t = u/α = −w/β,        t² ∈ L,  t ∉ L.

Every other ray lacking coordinates over L likewise lies
in span(U,P). For any Z in S having coordinates over L
the square (Y·Z)² is in L. Expanding it gives

    (U·Z)(P·Z) = 0.

Thus S is contained in the **three coordinate planes of
one orthogonal frame**. In these coordinates a,b are on U⊥,
s is on P⊥ and Y is on span(U,P). Each has both permitted
coordinates nonzero. For example a·P and b·P are nonzero
and neither a nor b is parallel to P. Likewise s·U = 1
and s is not parallel to U. So each plane is represented
by a non-axis ray, and independence forbids any axis in S.

## 2. An octant forces that frame to be the missed basis

Choose a closed octant of this frame and select **all non-axis
rays** in that projective octant. Two of them always have a
common nonzero coordinate and their coordinate signs agree
there, so this is independent. It meets every basis containing
a non-axis plane ray. Indeed a plane pair with its axis has
exactly one plane member in the octant. For a side basis with
a plane ray h and two interiors, if h misses the octant the
two interiors have the required signs in its two positions.
Their remaining signs are opposite after orienting them to
agree in those two positions, hence one works.

Every met basis contains a non-axis plane ray by §1. In the
one-failure case one can choose an octant hitting B as well
unless B is the axis triple. In the deletion case all missed
bases contain v. If v is a non-axis, use an octant containing
v. If v is an axis, any basis through v besides the axis
triple contains two non-axis plane rays. Thus in both cases
the axis triple must be present and missed.

**No private rays.** Here v must be one of the axes. All
bases avoiding the axes are side bases whose plane member
is selected. Take another basis through v, which exists by
hypothesis. One of its two plane members is unselected.
That member could be in no side basis, since such a basis
would miss S and avoid v. Thus it is private, impossible.

**One missed basis with some single blocker.** Every basis
avoiding the axes is again a side basis whose plane member
is selected. In each coordinate plane there must be side
bases with plane rays of **both** signs of the product of
their two nonzero coordinates. Otherwise choose an octant
missing all the side normals in that plane. Use the octant
selection, dropping its members in that plane and adding
the perpendicular axis. The side bases at that plane were
already met by interiors, and the changed bases through the
axis are hit. This gives a colouring, as in
[056 §3](../base-types/056-six-after-deleting-a-basis.md).
Thus each axis has at least two blockers in S, a contradiction.

We conclude E = L in both cases.

## 3. Finishing the degree bound

By 064h, if S generates, F = E and [E:L] ≤ 2. If S does not
generate then 064h gives exactly one missed basis with three
single blockers. Sections 1–2 give E = L, and 064h §4 gives
F contained in L(√Δ). For the reverse inclusion we check
that the actual root f of the binary quadratic in 064h (2)
is defined over F in the coordinate system of §1.

Indeed choose a representative Z of some member of S with
f·Z nonzero, possible since S spans. Scale f to make that
product one. Then |f|² is in F by c(f,Z). For each basis
vector R in s,a,b, the identity

    f·R = t(f,Z,R) |f|² |Z|² |R|² / (Z·R)

puts the required inner product in F, by
[049b §2](../fields/049b-the-field-of-squared-cosines.md).
Hence f is defined over F. A nonzero binary quadratic with
an F-rational root has square discriminant over F, proving
equality. This also covers a repeated root or one at infinity.

Consequently, if the internal squared cosines of S are rational,
F is rational or real quadratic. In the latter case the graph
has at least two labelled real placements by
[049d](../fields/049d-real-embeddings-and-one-generator.md).
If there is just one labelled placement up to isometry,
rationality on any one such S gives integer projective rays
after rotation. The statement says nothing about rational
unit representatives.
