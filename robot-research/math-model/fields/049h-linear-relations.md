# A linear relation on every ray leaves only square roots

Work in real dimension three. Fix a subfield K of ℝ. In the main
application the inner product is ordinary, but the proof allows
any positive definite symmetric matrix D over K. A **K-ray**
has a nonzero representative in K³. A **K-plane** has an equation
with coefficients in K, equivalently a K-ray as its D-normal.

**Theorem.** Suppose X has minimum cardinality among real KS systems.
If each ray of X lies on some K-plane, then **each ray individually
has projective coordinates of degree at most two over K**. All
non-K rays in any one connected component of the graph induced
by the non-K rays have the **same** quadratic field. The whole
coordinate field over K is multiquadratic.

The hypotheses allow a different plane for each ray. The planes
can be absent from the configuration in the sense that their
normals need not belong to X. The assumption of minimum cardinality
is used only to forbid a collision under a deformation preserving
all perpendicularities.

For example, in **any frame**, if every vector has a rational
linear dependence among its three coordinates, all squared cosines
belong to a totally real multiquadratic field. Contrapositively,
if the squared-cosine field is not contained in such a field,
**in every frame some ray has three ℚ-linearly independent
coordinates**. Its perpendicular plane contains no rational ray.
The same reasoning applies to any choice of K.

## 1. Propagating a single variable

Use all geometric bases and pairs. Minimum cardinality gives three
elementary properties.

* Each ray is in a base. Otherwise, after deletion it could be
  restored at zero.
* Each ray has at least three neighbours. Two neighbours must be
  its two mates in a base, and we could restore its value from theirs.
* There is no assignment of real rays to the labels preserving all
  perpendicularities that identifies two labels. The image would
  have fewer rays and a colouring would pull back. In particular
  all three labels in a base remain distinct and form a base.
  See also [049d §5](049d-real-embeddings-and-one-generator.md).

Each non-K ray x lies on a **unique** K-plane Lₓ, since two distinct
ones intersect in a K-ray. Its only possible K-neighbour is the
normal of Lₓ. Write P(Lₓ) for the projective line of rays in Lₓ.

If x,y are adjacent non-K rays, the restriction of the bilinear
pairing to Lₓ × Lᵧ is nonsingular. Rank zero would make two planes
orthogonal. In rank one the pairing factors as a product of two
K-linear forms, one on each plane. One must vanish, making its
ray a K-ray. Hence, for this edge,

    z ↦ Lᵧ ∩ z⊥

gives a projective isomorphism P(Lₓ) → P(Lᵧ) over K with x ↦ y.
In two chosen plane bases its matrix is obtained by applying a
quarter-turn matrix to the two coefficients of a linear form.
The reverse edge gives its inverse.

Fix one component C of the non-K rays. Follow these isomorphisms
along a spanning tree from a root x. Every other edge gives a
projective transformation of the root line fixing x. Unless the
transformation is the identity, its fixed-point equation is a
nonzero polynomial of degree at most two over K. For a matrix

    (a b)
    (c d)

in an affine coordinate z the equation is cz²+(d−a)z−b = 0.
The root is non-K and hence is in a quadratic extension of K.
Every ray in C generates precisely the same extension since
the tree maps have inverses over K.

## 2. Why some transformation must be nonidentity

Otherwise let the root run over its **whole real projective line**.
The tree assigns every member y of C bijectively to the rays of
Lᵧ as the parameter varies. All other edges within C are automatic.
Every edge leaving C ends at a K-normal, so it too persists. Keep
the rest of X fixed.

No base can have all three rays moving in C. Indeed use homogeneous
root parameters (s,t). The three moving representative vectors are
linear in s,t and each is nonzero for (s,t) ≠ (0,0). Their determinant
is a homogeneous cubic, nowhere zero on the unit circle by mutual
orthogonality. This is impossible by continuity between antipodes.

A base through x therefore has exactly two moving rays x,y and a
fixed ray h. Two fixed mates would determine x, so h is the only
one. We have Lₓ = Lᵧ = h⊥. By the degree bound x has a further
neighbour w, necessarily moving since h is its only possible
K-neighbour. Choose a ray on both L_w and Lₓ. There is one even
when the planes coincide. Move w to that ray. Now w and y are
both in Lₓ perpendicular to x, so they coincide. This contradicts
minimum cardinality and proves the theorem.

The proof is constructive. The matrix of a single closed walk in
each component determines its quadratic. There are at most two
possible placements of that component on the specified planes,
with the other labels fixed, subject to all the perpendicularities.
For the given non-K placement both conjugates are real. Conjugating
one component separately preserves all edges and hence cannot cause
a collision in a minimum system. This operation need not preserve
every original non-edge.

## 3. When the known rays meet every base

Let S denote **all** the K-rays of X. Suppose S meets every base.
This supplies the plane hypothesis automatically, since every ray
belongs to a base. We now show that a component outside S must
be large.

**Component bound.** Such a component contains at least ten rays.
If |X| ≤ 30 it contains **at least fourteen**. In the latter range
there is at most one component outside S. Thus just **one quadratic
extension of K** suffices for the entire configuration. If in
addition |S| ≥ |X|−13 no extension is necessary.

For the proof use a slightly more general situation. In any
ray-critical X take any subset S meeting every base such that
each outside ray has at most one neighbour in S. Every outside
ray then occurs in exactly one base, with one mate in S called
its normal and the other outside S. Thus the outside rays in a
component form p disjoint pairs, with no triangle. The only
external contacts are to the normals. The hypothesis on neighbours
holds for the set of all K-rays by uniqueness of the K-plane
through each remaining ray.

Given a colouring after deleting this component, we need only
choose one endpoint of each pair whose normal has value zero,
avoiding edges between chosen endpoints. Give zero to both endpoints
when the normal is one. If all p pairs can be met simultaneously,
the same choice works on **any** subset by discarding selections.
This contradicts criticality. Two consequences follow.

* By the four-context lemma of
  [027e §1](../zero-arcs/027e-propagating-margins.md), p ≥ 5.
* The normals span three dimensions. Otherwise choose a unit
  direction perpendicular to them all. In each pair select the
  endpoint with greater absolute projection onto that direction,
  breaking ties arbitrarily. Each has squared projection at least
  1/2. If two selected endpoints were perpendicular, they would
  span the direction and give equality. Each endpoint with
  projection 1/2 in square has a unique perpendicular partner
  spanning the direction with it, already its own mate. This
  is impossible.

In particular |S| ≥ 3 whenever there are outside rays.

Now let |X| ≤ 30. For p = 5 the remainder has at most twenty
rays. Each of the normals must be forced zero in that remainder,
since selecting even one leaves at most four pairs to meet.
But [051e](../connectivity/051e-integer-forced-zero.md) requires
twenty rays to force a zero and the forced ray lies in no base.
Deleting it would leave any other forced zero still forced, since
one can always restore the deleted ray at zero. This is impossible
on nineteen rays.

For p = 6 the remainder has at most eighteen rays, so **each**
normal can be selected in some colouring by 051e. Any five of
the six pairs must therefore be impossible to meet simultaneously.
Indeed choose the normal of the omitted pair and restrict the
proposed selections to the pairs still needed.

This is impossible by a short graph argument. Each endpoint has
at least two neighbours outside its pair. Otherwise omit the pair
of its sole outside neighbour, or any other pair if it has none.
That endpoint together with a selection on the four remaining
pairs works. Here an outside neighbour means one of the twelve
vertices in a different pair.

Thus the graph on twelve vertices has minimum degree three, no
triangles and no four-cycles. A vertex of degree at least four
would have at least eight distinct second neighbours, giving at
least thirteen vertices. So it is cubic. At a vertex v take its
three neighbours and their six distinct other neighbours, two
**children** per neighbour. Two vertices remain. If they are
nonadjacent, these two together with the three neighbours of v
form an independent five. Otherwise one of the two remaining
vertices w has just two edges left, and must miss both children
of some neighbour a of v. Take w, those two children, and the
two neighbours of v other than a. This too is an independent
five, since a child cannot meet any other neighbour of v. Either
way the five vertices meet five different pairs, a contradiction.

We conclude p ≥ 7. Two components would use at least 28 rays
outside S and need at least three inside S. This proves the
component bound. Only the exclusion at p = 5,6 used the size
assumption and the earlier computer-assisted 051e.

## 4. A version purely in squared cosines

Fix an actual base B of a minimum X. Take a subset Y containing
B, one non-axis ray in each coordinate plane and one interior u,
and meeting every base. The non-axis rays exist since each axis
has degree at least three. Write

    K = ℚ(c(y,z) for y,z in Y),       F = ℚ(c(x,w) for x,w in X),

where c denotes the squared cosine. Then F/K is multiquadratic,
and **[F:K] ≤ 2 if |X| ≤ 30**. In the latter range F = K if
|Y| ≥ |X|−13. One can count further rays known over K towards
this last bound.

Indeed use the coordinates of [049b §2](049b-the-field-of-squared-cosines.md),
dividing coordinate i by the ith coordinate of the unit ray u.
The metric becomes D with diagonal c(u,bᵢ) in K. The proof of
049b on the three specified plane rays shows that all the rays
of Y have these rescaled projective coordinates over K. Applied
to all of X it similarly puts the coordinates in F. Conversely,
the squared cosines are obtained over K from these coordinates
and D. Thus their joint coordinate field over K is exactly F.
Apply §§1–3. For example, if [F:K] is odd it must be one, at
any order.

This is a relative result. K may already be large. The linear
relation theorem places no unconditional finite degree bound on
the squared-cosine field of a minimum KS set.
