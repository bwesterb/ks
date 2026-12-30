# Which single numbers can generate the field of a KS set?

Let X be a finite uncolourable set of real rays in dimension three.
Use all the perpendicularities, and set

    c(x,y) = (x·y)² / ((x·x)(y·y)),       F = ℚ(c(x,y) for x,y ∈ X).

We distinguish a single **field generator**, a single **squared
cosine** generating F, and the single **multiplicative generator**
of [049](049-one-multiplicative-generator.md). They have quite
different consequences.

1. **Every real embedding of F gives another real placement of
   the same labelled graph**, with the squared cosines transformed
   by that embedding. There are no exceptional real embeddings.
   This extends the positive-definiteness criterion in
   [Fields.Main](../../lean-structure/Fields/Main.lean) and needs
   no reciprocity theorem.
2. **Every** finite real KS graph has a placement with F = ℚ(α)
   for an algebraic α. In fact every number field inside ℝ occurs
   as ℚ(c(x,y)) = F on the same ray-critical graph on 50 rays.
   But if a single measured c(x,y) generates F, it must be
   algebraic, with **every real conjugate in [0,1]**.
3. If all faithful placements of a graph are congruent with labels
   fixed, F has **exactly one real embedding and odd degree**.
   In particular if F is totally real it is ℚ. No hypothesis on
   the coordinate field is needed. The automorphism group of such
   a graph has order at most 24.
4. Minimum cardinality gives an additional restriction even in the
   presence of a motion. The images of every squared cosine of two
   different rays stay uniformly below one. More generally the
   field of projective cross ratios of the configuration is exactly
   F. Any four collinear projective points have cross ratio bounded
   away from 0,1 and infinity under all real embeddings.

These conclusions concern the real subfields and the specified
elements in them. A bound on absolute field degree for all minimum
systems does not follow here. [049c](049c-arbitrary-fields-and-a-motion.md)
shows why ray-criticality alone leaves so much room.

## 1. Why the sign of the form is forced

Take a base b₁,b₂,b₃ and an interior ray u, meaning that all three
coordinates are nonzero. They exist by
[049b](049b-the-field-of-squared-cosines.md). Give u unit length.
Use uᵢ bᵢ as frame vectors. All rays then have representatives Xₐ
in F³ by 049b, the distinguished interior has coordinates (1,1,1),
and the metric is

    D = diag(c(u,b₁), c(u,b₂), c(u,b₃)).

Let σ be **any** embedding of F into ℝ. Apply it to D and the
representatives. All squared norms in this form stay nonzero by
injectivity. Distinctness and the entire perpendicularity graph
are preserved by the same argument on minors and inner products.

If σ(D) has mixed signs, assign 1 to rays of the minority sign
of the squared norm. Two orthogonal such rays would span a
two-dimensional subspace of that sign, impossible. Each base
has exactly one such ray, since its orthogonal representatives
diagonalise the form and the numbers of signs cannot change.
This is a colouring. Thus the form is definite, and its diagonal
sums to one, so it is positive definite.

Scale the three coordinates by the positive square roots of the
new diagonal. This gives the promised Euclidean placement, with

    c(σx,σy) = σ(c(x,y))

in the evident notation for the new rays. Different embeddings
give different labelled squared cosines because these generate F.
For a nonorthogonal distinct pair all images are strictly between
zero and one. The argument works in any ordering of F as well,
using signs and dimensions without taking square roots.

This also shows that if F is a number field and K is the coordinate
field in any orthonormal base of X, **every** real embedding of F
extends to [K:F] real embeddings of K. Indeed the two radicands
in 049b are ratios of positive diagonal entries at every real place.
Moreover F equals the field of the closed-walk invariants used
in the Lean development, by the trace identity of 049b.

## 2. A single field generator versus a single angle

A given finite real KS graph has an algebraic placement by real
closed field transfer, as in 049b §5. Its finitely many squared
cosines generate a number field. Use the
[primitive element theorem](https://stacks.math.columbia.edu/tag/030N).
A generator need not occur among the measurements.

Suppose F = ℚ(c) for one measured squared cosine. If c were
transcendental we could send c to a negative transcendental
number by a real embedding. This contradicts §1. If c is algebraic,
each real conjugate gives an embedding, so every one lies in
[0,1]. For example √2−1 cannot serve as this generator, since
−√2−1 is also real. More generally, if any measured c has a
real conjugate outside [0,1], the finite extension F/ℚ(c), when
finite, must have even degree. A real embedding of the smaller
field always extends across an odd-degree extension, since a
primitive element has an odd-degree minimal polynomial with a
real root after applying the embedding to its coefficients.

For a totally real number field F this has a further consequence.
Every nontrivial squared cosine fails to be an algebraic integer.
Its norm is strictly between zero and one.

**Converse on fields.** Let K = ℚ(α) be any number field inside ℝ.
In the 50-ray construction of 049c take its fixed anchor with
pole e₁ and a rational unit pole p perpendicular to e₁ for the
moving piece. In the notation there take q = e₁ and a rational
unit r completing p,q. The second moving axis is

    v = C(t)q + S(t)r,    C(t) = (1−t²)/(1+t²),    S(t) = 2t/(1+t²).

Both q and v are actual rays. For t = α+m the measured value
c(q,v) is f(α+m) with f = C². All but finitely many integers m
preserve the intended graph. For distinct conjugates αᵢ,αⱼ the
two rational functions f(X+αᵢ) and f(X+αⱼ) differ. A nonzero
period would repeat the poles of f infinitely often. Exclude the
finitely many m where the values agree or have a pole. The
remaining choices give [K:ℚ] distinct images of c(q,v). Thus

    K = ℚ(c(q,v)) = F,

since all coordinates are in K. The criticality proof of 049c
is unchanged. This gives an exact classification of the fields
generated by a single squared cosine in ray-critical systems,
without requiring a prescribed value of the generator.

## 3. Rigidity with labels fixed

Suppose all faithful real placements agree up to a single
orthogonal transformation preserving labels. There is an
algebraic placement by §2, so the common F is a number field.
Section 1 shows F has only one real embedding. The remaining
embeddings come in conjugate pairs, proving odd degree. Every
subfield also has a unique real embedding, since the relative
degree is odd. In particular **every measured squared cosine**
has just one real conjugate. No nonrational totally real element
can belong to F. If F = ℚ the existing
[rational systems theorem](../../lean-structure/Fields/Main.lean)
gives integer homogeneous coordinates after a rotation.

A permutation automorphism of the graph is now realised by a
unique rotation. Use the sign of a representative isometry with
determinant one. Uniqueness follows since a rotation fixing the
three axes as rays has only sign choices and fixing u eliminates
them. The rotation has a matrix over F in the scaled frame of
§1. Indeed, the images of the three axes and (1,1,1) determine
its matrix projectively over F. One solves for the relative
column multipliers by expressing the last image in the basis of
the first three. If the rotation matrix is λA with A over F,
metric preservation gives λ² ∈ F and determinant one gives
λ³ ∈ F. Thus λ ∈ F.

For rotation angle θ its trace is 1+2 cos θ. The rotation has
finite order, so 2 cos θ is a totally real algebraic integer
(the sum of a root of unity and its inverse). It is therefore an
integer. The possible orders are **1,2,3,4,6**.

Here is the size bound without a classification theorem. Let the
group have order N > 1. Count pairs of a nonidentity rotation and
a fixed point on the unit sphere. Each rotation fixes two poles.
For the orbits of poles let the stabiliser orders be aᵢ. These
are cyclic rotation groups about the pole. Counting both ways gives

    2−2/N = Σᵢ (1−1/aᵢ).

There are two or three orbits. With two, both aᵢ equal N, so
N ≤ 6. With three, order the stabilisers increasingly. Their
reciprocals sum to more than one, leaving (2,2,c), (2,3,3) or
(2,3,4) amongst the allowed orders. Consequently N ≤ 24.

The argument needs uniqueness **with labels fixed**. A conjugate
may permute a configuration as an unlabelled set, as happens
for Peres 33. Minimum cardinality alone has not been shown to
give labelled rigidity.

## 4. The projective field

Let P be generated by the coordinate ratios in §1 after scaling u
to (1,1,1). We have P ⊆ F by 049b. To see the reverse inclusion
consider the equations for an unknown symmetric matrix A,

    Xₓᵀ A Xᵧ = 0     whenever x is perpendicular to y.

Their real solution space is **one-dimensional**. It contains D.
If it contained A independent of D, move along A−sD. After
normalising D to the identity, the symmetric matrix corresponding
to A has at least two distinct eigenvalues. Choose s strictly
between consecutive eigenvalues and avoid the finitely many
values giving a zero norm to one of the marked rays. This gives
a nonsingular mixed-sign form and the forbidden colouring of §1.

The equations have coefficients in P. Thus their one-dimensional
kernel is generated over P. Normalise by trace one to get D itself
over P. Hence F = P. This proof also shows that **five independent
equations from perpendicular pairs determine the metric** from
any projective placement of the labelled KS system. If one already
uses a base as axes, only two more independent equations besides
the three off-diagonal zeros are needed.

The same P is generated by projective cross ratios. Allow both
four points on a projective line and four lines through one point
joining it to other points of X. These ratios are in P by evaluating
determinants. Conversely project from bᵢ onto the line through
bⱼ,bₖ. In the coordinate Xⱼ/Xₖ the points bₖ,bⱼ and the image
of u are 0,∞,1. The image of any further point gives exactly a
coordinate ratio as a cross ratio, except when the value is
already 0,∞ or 1.

## 5. The extra restriction at minimum size

Assume X has minimum cardinality. Consider all assignments of unit
vectors to the labels preserving the displayed perpendicularities.
This set is compact, since it is closed in a finite product of
spheres. A coincidence as rays in any such assignment would give
a smaller uncolourable system. Indeed a colouring of the smaller
image would pull back. No orthogonal pair can collapse. Thus

* there is a uniform positive lower bound for 1−c(x,y) for
  distinct labels, and
* for four distinct rays in one plane the cross ratio stays in
  a compact subset of ℝ excluding 0 and 1 over the placements
  retaining coplanarity. In particular this holds over all real
  embeddings, since coplanarity is a determinant equation over F.

In the second assertion one can use ratios of products of planar
two-by-two determinants. Each determinant in absolute value is
the sine of an angle between the unit rays, bounded away from
zero. Permuting the points also bounds the complementary ratio.

For applications to finding *some* smallest system one can choose
one with the most perpendicular pairs and, subject to that, the
most coplanar triples. Then every nonzero squared cosine stays
uniformly positive too, and no new coplanar triple can arise.
The same compactness argument now applies to the pencils in §4.
These choices are unnecessary for the assertions about ordinary
collinear cross ratios.

In particular **no one such cross ratio can generate a purely
transcendental F**. More strongly, if t is a transcendental one
of them, take any transcendence basis (t,t₂,…,tₖ) of F containing
it. Then

    [F : ℚ(t,t₂,…,tₖ)] is finite and even.

It is finite by finite generation. Otherwise an embedding of the
rational function field taking t to an arbitrarily large value
algebraically independent of t₂,…,tₖ would extend by odd degree,
contradicting compactness. This is a restriction on geometric
parameters, even when the abstract field needs only one generator.
It does not exclude motions on a compact real curve.

For instance if F = ℚ(s) with s transcendental, every nonconstant
squared cosine written as a rational function of s must have even
degree. Indeed its denominator in lowest terms has no real root,
since an unbounded interval of values would be available by real
embeddings. Its numerator has degree at most that of its denominator
by boundedness at infinity. For a minimum system it also stays
uniformly below one, including at the point at infinity.
