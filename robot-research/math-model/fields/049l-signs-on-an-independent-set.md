# At most two square roots recover the signs of an independent set

Let S be any finite set of distinct, pairwise nonorthogonal real
rays in dimension three. Use unit representatives and put

    cᵢⱼ = (xᵢ·xⱼ)²,      tᵢⱼₖ = (xᵢ·xⱼ)(xⱼ·xₖ)(xₖ·xᵢ),
    L = ℚ(cᵢⱼ),          E = L(tᵢⱼₖ).

Signs of the representatives cancel. The question is what one
loses by keeping just squared cosines. This is a question about
fields of a given placement.

**Theorem, by hand.** The extension E/L is multiquadratic of
degree 1, 2 or 4. **One square root suffices if |S| ≥ 7, or if
any one triple of distinct rays has tᵢⱼₖ in L.** In particular
one suffices if any three rays are in a plane. The degree-four
case occurs already on six rays.

The result holds with any larger real base field in place of L.
The application to KS systems is [064h](../island-skeleton/064h-a-small-field-without-a-cap.md).

## 1. Labels of triangles

Write a triangle on indices for a three-element subset of S.
No perpendicularity is intended. Its label is the square class
of tᵢⱼₖ² in L*/L*². We use additive notation for this group
over the two-element field. Label zero means tᵢⱼₖ ∈ L.

The degree is two to the rank of the labels. Indeed tᵢⱼₖ² is
the product of the three c values. Products of square roots of
independent classes give a basis of a multiquadratic extension.
For the usual induction, a square root of an element of L in
the extension must be an eigenvector of every sign change,
and so is a multiple over L of one basis product. Adjoining
a root of an independent class therefore doubles the degree.

If all rays lie in a plane every label is zero, by expanding
the three by three Gram determinant. In general, if S spans,
take any three linearly independent rays. The labels of
triangles containing at least two of those three generate
the full group of labels. To see this, fix the first ray s,
and give every ray the representative with s·x = 1, using
s itself unit. The squared length of x is 1/c(s,x).
The inner product of two such representatives is

    t(s,x,y) / (c(s,x)c(s,y)).

All inner products with the three reference vectors are
therefore known over the smaller extension, as is their
invertible Gram matrix. This gives every representative in
that basis, its metric, and all t values.

## 2. Four rays

Write the six signed inner products of unit representatives as

    12 = a,   13 = b,   14 = c,   23 = d,   24 = e,   34 = f,

and put A = abd, B = ace, C = bcf, D = def. All are nonzero.
The four triangle labels sum to zero. The four by four Gram
determinant vanishes. Its expansion gives

    A+B+C+D − AB/a² − AC/b² − BC/c²  ∈ L.                         (1)

Here the last three terms come from the three length-four cycles.
The contribution in every nonzero square class must vanish
separately, by the basis description of §1.

**The four labels occur in pairs.** Otherwise all are distinct
because they sum to zero. If all are nonzero, they span rank
three. The class of A occurs just once in (1), impossible.
Otherwise arrange that D has label zero. Then A = BC/c²
and B = AC/b² by comparing classes. These imply d = ef and
e = df, so f² = 1, impossible.

Suppose two different **nonzero** labels occur, on A,B and C,D
respectively. Then

    A = −B,        C = −D,        b² = c² = d² = e².              (2)

Indeed the first two follow from their classes in (1). In
the sum class we have AC/b² + BC/c² = 0, so b² = c², and
the first two identities give the other equalities.
Thus the pairs 12 and 34 have all four cross magnitudes equal.
The two labels are the classes of a² and f² respectively.
In particular at least one of a² and f² differs from that common
squared magnitude.

## 3. If any label is zero

Assume S spans. We can take a linearly independent triple
with label zero. If the given zero triangle is coplanar,
adjoin one ray outside its plane. At least one of the other
triangles then has label zero by §2 and each is independent.

Take this triple for the basis e₁,e₂,e₃ as in §1. Its Gram
matrix is over L, all its entries are nonzero and the dual
basis uᵢ with uᵢ·eⱼ = δᵢⱼ is defined over L. A further ray
either has all three new labels zero or has one zero and
two copies of the same nonzero label. In the first case
it is defined over L.

In the second case let j,k be the two basis indices giving
the zero triangle with this ray, and i the third. Give the
ray the representative X with X·eⱼ = 1. Its squared length
is in L. The dot product X·eₖ belongs to L, while X·eᵢ = α
is outside L with square in L representing the nonzero label.
These statements follow from the same triple product as
in §1, now normalising with eⱼ. Specifically

    (X·eᵢ)(eᵢ·eⱼ) = t(X,eᵢ,eⱼ) |X|² |eᵢ|² |eⱼ|²,

where t is evaluated on unit representatives. Hence

    X = P + αuᵢ,       P·eᵢ = 0,       P·uᵢ = 0.

Here P is over L and the last equality follows by expanding
|X|². The vector P is nonzero and the two perpendicularity
conditions specify a line since uᵢ is not parallel to eᵢ.

Now suppose another ray Y = Q + βuₗ has a **different**
nonzero label. The four factors 1, α, β, αβ belong to
distinct square classes in the sense of §1. Only one can
have a nonzero coefficient in X·Y since (X·Y)² lies in L.

* If i = l, then P and Q are parallel. Both P·Q and uᵢ·uₗ
  are nonzero.
* Otherwise P·uₗ is nonzero. Its vanishing would make P
  perpendicular to uᵢ and uₗ, so parallel to the remaining
  basis vector, which is not perpendicular to eᵢ. Similarly
  Q·uᵢ is nonzero.

Both cases are impossible. Thus all the triangles needed in
§1 together give rank at most one.

## 4. If no label is zero

If the labels agree there is nothing to prove. Otherwise
some two triangles sharing an edge have different labels,
since one can change one index at a time between triangles.
By §2 we can take 123,124 of label P and 134,234 of label Q,
different and nonzero. Write h = b² and arrange f² ≠ h.

Take any further ray x. The label on 34x must be Q.
Otherwise in 134x the triangles 134 and 34x have different
labels. Then 34 is a cross pair in (2), and so is one of
13,14. This gives f² = h, impossible.

In 134x the labels of 13x and 14x agree. Call them U.
Similarly 23x and 24x have one label V.

* If U and V both differ from Q, (2) forces t₃₄ₓ to be
  opposite to both t₁₃₄ and t₂₃₄, already opposite.
* If U = V = Q, both 123x and 124x require 12x of label
  P. They force t₁₂ₓ opposite to both t₁₂₃ and t₁₂₄.

Thus exactly one differs, say U ≠ Q and V = Q.
In 123x the labels must be paired, so U = P and 12x
has label Q. In 134x we have

    c₃ₓ = c₄ₓ = h,         t₃₄ₓ = −t₁₃₄ = t₂₃₄.

After choosing its sign, the unit representative of x has
the same dot products with rays 3,4 as the unit representative
of 2. Hence x is the reflection of 2 in their plane, since
it is distinct from 2. Swapping 1 and 2 gives the only other
possibility, the reflection of 1 in the same plane.

There are at most six rays. All labels on triangles with one
new index are P or Q. If both new rays are present the common
reflection exchanges old and new pairs and fixes 3,4, so
triangles using both new rays give no further labels. This
proves the theorem.

In fact at order n ≥ 7 **some triangle always has label zero**.
The only remaining case is one common nonzero label. By (1)
the four t values then sum to zero on every four indices,
since the three four-cycle terms are in L. For any set A of at
most three indices let T(A) sum t over triangles containing A.
Summing the four-term identities over four-sets containing A
gives

    (n−3−|A|) T(A) + Σ_{i in A} T(A−{i}) = 0.

A triangle missing just one element of A is counted once.
Starting from the empty set gives T(A) = 0 successively up
to size three, impossible since the individual t are nonzero.

## 5. Sharpness

Let z = (√10−√6)/2 and take six rays

    (0,1,±z),      (±z,0,1),      (1,±z,0).

Here z+1/z = √10. Squared cosines across pairs are 1/10,
and within each pair 1−4/10 = 3/5. Thus L = ℚ. Triangles
with one ray of each kind have label 10. Those with both
rays of one kind have label 15. The classes are independent,
so E = ℚ(√10,√15). No KS property is claimed for these
six rays.
