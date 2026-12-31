# Eleven rays and the lost signs

Let S consist of at least **eleven distinct real rays in dimension
three**. Measure all the squared cosines, keeping the labels. Two
placements are congruent when an orthogonal map takes each ray to
the ray of the same label. We can always use a rotation by
negating the map if necessary.

**Theorem, by hand.** These measurements determine S up to
congruence, with exactly the following exception.

* There is an orthonormal frame in which every ray has at least
  one zero coordinate, and in **each** coordinate plane there is
  a ray with just that coordinate zero.

In the exception there are exactly two congruence classes. To
get from one to the other, choose one coordinate plane and
reflect its non-axis rays in either axis of that plane. Leave
everything else alone. The bound eleven is sharp.

**Field consequence.** Write L for the field generated over ℚ by
the measurements. Outside the exception, S has projective
coordinates with a positive definite metric, **all over L**.
Equivalently every cyclic product of unit inner products belongs
to L. In the exceptional case the same statements hold after
at most one square root, which can be taken from any triple
with one non-axis ray from each plane.

The metric matters. We are free to choose a basis for the
three-dimensional vector space. Turning the metric into the
identity can cost extra roots. The statement concerns the given
directions, independently of any KS property. In particular
there is no rigidity assumption.

## 1. A common coplanar triple

Compare two placements giving the same measurements. First suppose
there are three labels coplanar **in both**. Their signed Gram
matrices agree after changing unit signs. Indeed the determinant
fixes the product of the three off-diagonal entries. If an entry
is zero the other two signs can be chosen freely. Align the
triples by an orthogonal map and call their plane H.

For every further unit vector its projection p onto H is known
up to a common sign of its two coordinates. The three measurements
give the values of the quadratic form ppᵀ on three different
directions in H, and a nonzero binary quadratic has at most two
projective roots. Orient the vectors to agree in projection.
The normal to H, if present, is also fixed. What can still
change is the sign of the height of each ray with both height
and projection nonzero.

Divide those rays into unchanged and changed heights. For one
of each, write p,q for projections and h,k for heights. Then

    (p·q + hk)² = (p·q − hk)²,

so p·q = 0. If just one group occurs the placements are congruent,
using reflection in H if needed. Otherwise the projection lines
of the two groups are fixed and perpendicular in H. Take these
lines and the normal as coordinate axes. Now every ray is on a
coordinate plane. Each plane has a non-axis ray, since even H
contains the three original rays. The change is precisely the
reflection in the statement.

Conversely this change preserves every squared cosine. Across
different planes two non-axis rays have just one overlapping
coordinate. For one non-axis ray from each of the three planes
the product of the three pairwise unit inner products is
nonzero and **changes sign**. This product is invariant under
unit sign choices and orthogonal maps. Thus the change really
gives a different congruence class.

## 2. Finding a reference triple

Assume now there is **no** triple coplanar in both placements.
We will align a linearly independent triple e₁,e₂,e₃ such that
none of the three is perpendicular to both the others.

If there is a perpendicular pair, use it for the first two
axes and complete to orthonormal frames in the two placements.
All squared coordinates are known, since they sum to one.
Each coordinate plane has at most two members, by the assumption
of no common coplanar triple. Choose any interior ray as the
third reference. Adjust axis signs to align it.

If there is no perpendicular pair, the following observation
works already at seven rays. Some triple has the same product
of its three unit inner products in both placements. Otherwise
choose unit signs so the first vector has opposite inner
products with all the others in the two placements. Comparing
triples through the first vector shows that all other
off-diagonal entries are opposite too. The two Gram matrices
would sum to twice the identity, impossible since their ranks
sum to at most six.

On the agreeing triple the signs can be aligned. Its Gram
determinant is the same in both placements and cannot vanish
by the assumption of this section. This gives the desired
reference triple.

## 3. At most ten

Keep this aligned triple fixed. Let uᵢ be its dual basis, so
uᵢ·eⱼ = δᵢⱼ. For a label whose ray changes, take unit
representatives x,x′. The three inner products with the
reference vectors have the same absolute values in both.
After a possible reversal of x′, just **one** nonzero entry
changes sign, say the one at i. Consequently

    x = p + a uᵢ,        x′ = p − a uᵢ,        a ≠ 0.

Here p is perpendicular to eᵢ by addition and perpendicular
to uᵢ by equality of the lengths. It is nonzero since the
rays differ. The two conditions specify a line, since eᵢ
is not parallel to uᵢ by §2. Thus for each i all the labels
using i lie in one plane in **both** placements. There are
at most two such labels for each i.

Fix any one changed label. For every unchanged ray z equality
of the squares of the two inner products gives

    (p·z)(uᵢ·z) = 0.

So the unchanged rays lie in two planes and there are at most
four of them. This gives at most 2·3 + 4 = 10 labels in all.
The argument also works when some measurements vanish.

Hence for eleven or more rays any incongruence is obtained by
§1. To see the uniqueness of the other congruence class, in a
covering by the three coordinate planes one of them contains
at least four rays. Every other such covering must contain
that plane since a different plane can meet it in only one
ray. The orthogonal pair of remaining axes in that plane is
determined by the projections of the off-plane rays. Finally
the three ways of doing the reflection in §1 are congruent
to each other. Reflecting in a coordinate plane globally
performs two of them at once.

## 4. Descent to the field of the measurements

Take a signed unit Gram matrix G for S. Its entries generate a
finite multiquadratic extension of L. Every automorphism over L
changes at most the signs of the entries. We claim the resulting
matrix G′ is again a real Gram matrix. Positive semidefiniteness
needs checking, since a field embedding need not preserve order.

The rank is preserved. In rank two a positive definite principal
block of order two suffices, and every pair of distinct rays
gives one. In rank three with a perpendicular pair, extend that
pair to an independent triple. Its determinant is unchanged
since the triple product vanishes. In rank three without a
perpendicular pair apply the rank argument of §2 directly to
G,G′. We get a triple on which signs can be aligned. If this
triple is dependent, take a fourth ray outside its plane.
On the four triples of these four rays the product of the
sign changes is positive, since every edge occurs twice.
Thus at least one of the other three triples agrees, and
any such triple is independent. In every case there is a
positive definite principal block of full rank. This suffices
by taking the Schur complement, which must be zero.

It follows that in the unique case every such G′ agrees
with G up to signs on the vectors. Every cyclic product of
entries of G is then fixed, hence in L. In the case of two
placements the same argument works after adjoining the triple
product of §1, whose square belongs to L.

For completeness let K be the field of cyclic products, allowing
two-step returns so L ⊆ K. To recover projective coordinates over
K, take a spanning tree in each component of the graph of
**nonzero** inner products. Starting with scale one at a root,
scale each child so its inner product with its parent is one.
All squared scales belong to L. Every entry of the new Gram
matrix belongs to K. Indeed it is zero between different
components, and on an extra edge use the cycle formed with the
tree path. Scaling preserves membership of the cycle product
in K, and all path factors are one. Choose a maximal independent
subset as basis, using its new Gram matrix as metric and adding
an orthogonal unit vector if necessary. Solving for each ray
uses only this field. Conversely, from projective coordinates
and metric over K one recovers every unit cycle product in K,
since the lengths occur in pairs.

## 5. Sharpness at ten

Use the ten opposite-vertex lines of a regular dodecahedron.
Explicitly take φ = (1+√5)/2 and the following representatives.

    (1,±1,±1),       cyclic permutations of (0,φ−1,±φ).

They have squared length three. All inner products of different
representatives are ±1 or ±√5 by φ(φ−1) = 1. Conjugating √5
gives a second placement with identical squared cosines.
The unit triple product for (1,1,1), (1,1,−1), (0,φ−1,φ)
is −√5/27, so the two placements are incongruent. In particular
the field of squared cosines is ℚ while the field of cyclic
products is ℚ(√5).

No three rays are coplanar. If k of the three off-diagonal
magnitudes are √5, the unnormalised determinant is

    18 − 12k ± 2·5^(k/2),

nonzero for k = 0,1,2,3. Thus three planes cannot cover even
seven of these ten directions.

## 6. Consequence for subsets of small KS systems

Take a ray-critical system X of order at most 31 and any set S
of at least eleven of its rays with at most fourteen omitted.
Then **all cyclic products on S belong to its own squared-cosine
field**, and S can use that field as in §4.

Indeed if the exceptional three planes occur, at most fourteen
rays of X are interior to the resulting frame. By the
[computer-assisted classification 047f](../interior/047f-fourteen-interiors.md)
the system is Conway–Kochen 31. Its integer representatives
give rational cyclic products directly. The classification
is used only in this section.

The same conclusion holds, by hand, for any eleven or more rays
that cannot be covered by three coordinate planes. For example
it suffices that the perpendicularity graph on those rays has
a simple cycle longer than three, as also follows directly
from [070a §3](070a-hitting-odd-cycles.md).
