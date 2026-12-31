# A deletion colouring sees the whole field up to two square roots

**Update.** [064i](064i-one-square-root.md) reduces the bound
to **one square root in every case** and proves equality of
the fields when there are no private rays. It uses this note.

Let X be a ray-critical uncolourable family of at most 31 distinct
real rays in dimension three. Use its full perpendicularity graph
and all geometric bases. For any set S of rays put

    c(x,y) = (x·y)² / ((x·x)(y·y)),
    L = ℚ(c(x,y) for x,y in S),       F = ℚ(c(x,y) for x,y in X).

**Theorem.** Choose v belonging to as few bases as possible.
Delete v, take **any** colouring, and let S be its selected rays.
Then

* closure by common perpendiculars from S and v gives X,
* **F/L is multiquadratic of degree at most four**,
* if every ray is in at least two bases, **S alone generates X**
  and **[F:L] ≤ 2**.

The first two conclusions also apply to any independent S missing
just one basis, taking v anywhere in that basis. In that case
**[F:L] ≤ 2** if S alone generates, and [064g](064g-through-thirty-one.md)
gives the stronger formula for coherent S. No assumption on the
number of bases is needed. The selection need not fit in a cap.

Thus if F has finite odd degree over ℚ, **every** deletion
colouring as above gives the whole field exactly. If even one
of the selections has rational internal squared cosines, F is
a totally real multiquadratic field of degree at most four.
With labelled uniqueness up to isometry this forces F = ℚ
by [049d](../fields/049d-real-embeddings-and-one-generator.md).
The [rational systems theorem](../../lean-structure/Fields/Main.lean)
then gives integer homogeneous coordinates after rotation.

## 1. Recovering the metric on S

Let E be the extension of L by the signed products

    t(x,y,z) = (x·y)(y·z)(z·x)       with x,y,z unit in S.

It lies in F by [049b §2](../fields/049b-the-field-of-squared-cosines.md).
Whenever S spans, choose three of its rays as a basis, normalising
all representatives to have dot product one with the first unit
axis s. The metric and all these representatives are defined
over E, and their squared lengths are in L by
[049l §1](../fields/049l-signs-on-an-independent-set.md). Thus
all rays in the closure have representatives over E as well.

Here is a sufficient condition for [E:L] ≤ 2. Call any
selected neighbour of a ray its blocker. Suppose a met basis
s,y,z has **both** y,z blocked by other selected rays a,b besides
s. The blockers a,b are necessarily different. Projecting on
the three axes s,y,z gives for unit vectors

    a·b = (a·s)(s·b),        t(s,a,b) = c(s,a)c(s,b) ∈ L.          (1)

The rays s,a,b span. Indeed a and b have nonzero projections
in different directions in the plane s⊥. By 049l even one
such triangle product in L suffices for [E:L] ≤ 2. In this
case use s,a,b as the reference triple in that order. Their
normalised Gram matrix M is already over L.

## 2. If there are no private rays

A private ray is in just one basis. Write d for the minimum
**basis multiplicity**, attained at v, and suppose d ≥ 2.
Every missed basis contains v. Let k be their number, so
1 ≤ k ≤ d. Every unselected ray outside the missed bases has
at least two blockers. Indeed it is in at least two met bases
and the selected neighbours there must be different by
uniqueness of the common perpendicular.

Thus all those rays are in the closure of S. Each mate of v
in a missed basis has another basis, both of whose other
rays lie outside all missed bases. Indeed neither can equal v
or be perpendicular to v, by uniqueness of the common
perpendicular to v and this mate. Hence all mates are recovered,
then v. This part is by hand and needs no order bound.

Some met basis gives (1). When d ≥ 3 every unselected ray
other than v has at least two blockers, since it is in at most
one missed basis. Take any basis avoiding v. There is one by
[027c](../zero-arcs/027c-nine-required.md). When d = 2,
there are at most four mates in missed bases. A mate with
only one blocker belongs to just one met basis. At least
nine bases avoid v by 027c, so one avoids all those mates.
This proves E = F and [F:L] ≤ 2.

## 3. If one basis B is missed

This includes every deletion of a private v. By
[064g](064g-through-thirty-one.md) S together with any axis
of B generates X. Thus if even one axis has two blockers,
S alone generates X. In this case S spans. Indeed a coplanar
S could generate only rays in that plane and its normal.
Those are colourable, by selecting the normal.

We claim [E:L] ≤ 2 in **every** one-failure case.
If any axis of B has a single blocker, [064 §2](064-one-failure-generators.md)
gives a met basis as in (1). The argument there simply tries
that axis, dropping its one blocker. Without (1) one can pick
a free leaf from each still unhit pair at this blocker and
obtain a colouring. This also proves spanning in this case.

If every axis has at least two blockers, there are at least
six selected rays. Seven or more give the claim directly by
049l. For the six-ray case we give a short additional argument
in §5. This proves the theorem when S alone generates.

## 4. The possible second square root

Assume B has unique respective blockers U,V,W in S. Write
u,v,w for their unit versions in this section only. Set

    p = c(u,v), q = c(u,w), r = c(v,w),
    T = t(u,v,w), N = 1−p−q−r, G = N+2T, D = N²−4pqr.

We have E from §1, of degree at most two over L. A first
axis f blocked by U must lie in U⊥. The second axis is the
common perpendicular to V,f and the third is along the
projection of V onto f⊥. Indeed V is not f because U,V are
nonorthogonal. Hence the last condition, that W block the
third, is a binary quadratic for the projective ray f,

    (f·V)(f·W) − (V·W)(f·f) = 0       in U⊥.                       (2)

This form is nonzero, as seen at the common perpendicular to
U and V. If its discriminant is a square in a field over
which it is written, both solutions are defined there. A
possible root at infinity is already defined.

To track its discriminant, take the metric M in (1) and the
representatives U,V,W of §1 with respective squared lengths
dᵤ,dᵥ,d_w in L. Let H be the Gram matrix of an E-basis of
U⊥. The discriminant of (2) in this basis is

    Δ = dᵥ d_w det(H) (N−2T).                                     (3)

Indeed take unit v,w and project them onto u⊥. The determinant
of the resulting form in orthonormal coordinates is

    (v·w)² − (v·w)((v·w)−(v·u)(w·u)) − G/4 = T−G/4.

The negative term uses the squared area of the two projections,
equal to the unit Gram determinant G. Multiply by −4 and
restore the lengths and the change of planar basis to get (3).

If U,V,W are independent we can take f over **E(√D)**.
Indeed dᵤ det(H) and dᵤ dᵥ d_w G are both det(M) times a
nonzero square in E, by the change-of-basis formula. Thus
Δ is D times a nonzero square in E. This includes D = 0.

If U,V,W are dependent we have G = 0. Now N−2T = 2N and
(3) is a square in E times

    2N dᵥ d_w det(M) / dᵤ  ∈ L.

Thus in both cases one further square root **of an element
of L** suffices. By 064g the whole system follows by common
perpendiculars. This places F inside a multiquadratic extension
of L of degree at most four, proving the field assertion.

## 5. Six selected rays in three planes

Use the frame B. The remaining case of §3 has two selected
rays in each plane. Write u,v,w for unit representatives in
the planes with coordinates 1,2,3 respectively zero and use

    U = u₃²,       V = v₃²,       W = w₂².
    c(u,v) = UV,   c(u,w) = (1−U)W,   c(v,w) = (1−V)(1−W).       (4)

Assume [E:L] = 4. Then by 049l **no** triangle product is in L.
If any two u,u′ have U ≠ U′, (4) gives U/U′ and
(1−U)/(1−U′) in L and hence U,U′,V,W in L. The product
t(u,u′,v) would be in L since it equals

    V (UU′ + u₂u₃u′₂u′₃),

and the last product follows by expanding c(u,u′).
The same applies in all three planes. Thus the two rays in
each plane have identical coordinate squares and differ by
one sign.

The three numbers U,V,W have (2U−1)²,(2V−1)²,(2W−1)²
in L by the in-plane squared cosines. None is in L, since
one would give all by (4) and hence a triangle product in L.
Also V,W are in L(U). Conjugation over L therefore replaces
all three by their complements. By (4) we obtain V = 1−U,
W = U. Permuting coordinates if necessary, the six rays are

    (0,1,±z),      (±z,0,1),      (1,±z,0),      0 < z < 1,

and z² is sent to 1/z².

Select the first axis f and keep the last four rays. The
only unhit bases now have one of the first two rays as their
normal and two interiors as leaves, by 064 §1. A leaf has
form f + mℓ, where the possible transverse directions ℓ
for the two normals are

    ℓ₊ = (0,−z,1)/√(1+z²),     ℓ₋ = (0,z,1)/√(1+z²).

They have dot product h = (1−z²)/(1+z²) in (0,1).
A pair has slopes m and −1/m. A contact across the two
stars from slope m goes to slope −1/(hm). A leaf blocked
by a retained selection has absolute slope

    A = z√(1+z²)     or     C = √(1+z²)/z².

Contacts form a matching of leaves, as in
[056br §1](../base-types/056br-two-stars.md). On the pairs
they give paths or cycles. On a path, choosing a leaf forces
the next pair away from its contact. Thus a failure requires
two blocked leaves at the ends of a chain of implications,
including possibly two blocked leaves in the same pair.
Indeed orient a path from left to right. At each pair a
choice of the right-hand leaf forces the right-hand choice
at the next pair. A solution is a prefix of left choices
followed by right choices. If none works, a forced right
precedes a forced left or both occur at one position.
On a cycle each consistent direction works unless blocked,
so failure again gives such a chain.

Starting with a blocked slope m forces its mate −1/m,
blocking the next slope m/h. After j contacts the forced
choice has slope −hʲ/m and is itself blocked. Hence two
blocked absolute slopes have product hʲ for some j ≥ 0.
Since C > 1 and AC > 1, this requires

    z²(1+z²) = A² = hʲ.

But conjugation sends h to −h and the left side to C² > 1.
This is impossible. The two stars can therefore be filled,
giving a colouring. This contradiction excludes degree four
for E/L and completes the proof.
