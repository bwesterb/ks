# The smallest orders of poles at a binary place

Let X be a finite uncolourable system of real rays in dimension
three, F its field of squared cosines. At a **discrete** place
of F over two with residue field 𝔽₂, normalise ν(F*) = ℤ.
Write e = ν(2). Define

    D = max_{x,y in X} (−ν(c(x,y))).

Here c(x,y) is the square of a unit inner product, so D counts
the denominator in the **squared** table. Use all geometric
bases and perpendicular pairs.

**Theorem, by hand.**

* D ≥ 2.
* D = 2 requires e = 1. In particular with uniformizer √2 in
  ℚ(√2) at least one squared cosine has a pole of order three
  or greater.
* D = 3 requires e ≥ 2. Hence for e = 1 the only alternatives
  are D = 2 and D ≥ 4.
* For rational projective rays D = 2 exactly.

In either small case D = 2,3 we get the pattern of §3 in a
frame made of actual rays of X. The possible positive heights
of the three types are respectively (1,1,1) and (2,1,1) up
to permutation. In the first case all three parts of
[070 §3](070-the-unsquared-gram-matrix.md) occur. In the second
case there are exactly two parts. We do not claim existence
of a real KS system at D = 3.

## 1. Coordinates at a basis of non-maximal rows

By [069](../valuations/069-monsky-at-the-angles.md) some entry
has a pole, so D > 0. Use the notation Z,U of 070. By §4 there
is a basis B = (b₁,b₂,b₃) in Z. Define

    h(x) = max_i (−ν(c(x,bᵢ))).

Every height is an integer from 0 to D−1. The lower bound
follows by summing the three squared coordinates, the upper
from membership of the axes in Z. Use unit representatives
and an extension of the valuation to ℝ. The dot product gives

    −ν(c(x,y)) ≤ h(x)+h(y).

In particular D ≤ 2(D−1), giving the first assertion.

At height zero the unit vector has integral coordinates and
reduces to a coordinate vector or to (1,1,1). At positive height
multiply by the square root of π^h for a positive uniformizer π.
The resulting coordinates reduce to a nonzero binary vector
of square length zero. It must be one of

    λ₁ = (0,1,1),     λ₂ = (1,0,1),     λ₃ = (1,1,0).

All reductions are binary since the squares are. Call the
subscript the type. For two positive heights of **different**
types, the pole order is exactly the sum of the heights because
the reduced product is one.

For equal types the pole order is at most the sum **minus two**.
Write the common type as i with complementary indices j,k.
Divide the unsquared dot product by xⱼyⱼ. Then the k-term has
value zero under ν and residue one, while the i-term has
strictly positive value or vanishes. Both ratios are in F.
Indeed for position k,

    xₖ yₖ / (xⱼ yⱼ) =
       tr(P_{bₖ} Pₓ P_{bⱼ} Pᵧ) / (c(x,bⱼ)c(y,bⱼ)),

using unit projectors P and
[049b §2](../fields/049b-the-field-of-squared-cosines.md).
The same holds at i. The sum after division therefore has
valuation at least one **in F**, giving the stated saving
after squaring. Merely knowing that the original coordinates
are in an extension would not give this integer step.

## 2. Positive types have fixed parity data

Assume D = 2 or 3. At D = 2 the maximum is attained by two
different types of height one. At D = 3 it must be attained
at heights two and one of different types. Two distinct
types of height two would give four, and equal types cannot
exceed two by §1. Thus at least two types occur.

By 049b choose representatives X of the rays over F in axes
scaled from B, with positive diagonal metric

    Q(X) = d₁ X₁² + d₂ X₂² + d₃ X₃²,       dᵢ ∈ F.

Then c(x,bᵢ) = dᵢ Xᵢ²/Q(X). Each type i forces the valuations
of dⱼ,dₖ to have the same parity by equality of the two
leading coordinate orders. Two types make all three parities
equal. Multiply Q by a common scalar and rescale individual
axes by powers of π to arrange that all dᵢ are units. Take
primitive X, with all coordinates integral and at least one
a unit. We now have

    h(x) = ν(Q(X)).

The primitive reduction is the same binary label as in §1,
since its unit coordinates are exactly those achieving the
maximum. In the residue field 𝔽₂, every unit is 1 modulo π.
Its square is 1 modulo π² since ν(2) ≥ 1. Thus at type i,

    Q(X) ≡ dⱼ + dₖ   modulo π².                                  (1)

In particular **heights one and two never occur in the same
type**.

At D = 3 there is a unique type of height two. The other
positive types have height one. All positive rays occur in
a maximal pair and no zero-height ray does. The same holds
at D = 2 since at least two different types occur. Thus the
zero-height rays are exactly Z. Each positive type is contained
in a part of U. At D = 3 the height-one types are in the same
part, but still have no perpendicular pairs between them.

## 3. Colourings force all three types

Write Zᵢ for the height-zero rays reducing to the ith axis and
C for the height-zero rays reducing to (1,1,1). Let Uᵢ be
the positive rays of type i. By reduction and 070,

* among Z, right angles are possible only between different
  Zᵢ, and every basis in Z uses all three labels,
* each Uᵢ is bipartite, with outside neighbours only in
  Zᵢ or C,
* every basis not contained in Z consists of a pair of Uᵢ
  and a member of Zᵢ or C for some i.

Fix i. If there is no basis with two rays of Uᵢ and one of C,
select all Zᵢ, nothing from C or Uᵢ, and one side of Uⱼ for
each j ≠ i. This works. Thus **each positive type occurs in
a basis with C**. In fact for each i some connected component
of Uᵢ has such a basis and a neighbour in Zᵢ. Otherwise in
every component with such a basis one could additionally
choose a side.

Also at least two types i have a basis with two rays of Uᵢ
and one of Zᵢ. If all these bases used at most one type k,
select all C and all Zₖ, nothing else. This proves the claim.

Finally sum the three quantities dⱼ+dₖ in (1). Their sum
is 2(d₁+d₂+d₃), of valuation e. At D = 2 all three summands
have order one. After dividing by π they add to one in the
residue field. Thus e = 1. At D = 3 exactly two have order
one. After dividing by π their sum reduces to zero, forcing
e ≥ 2. This proves the restrictions on ramification.

For rational projective rays take primitive integer coordinates.
A squared norm has order at most one by reduction modulo four.
Hence D ≤ 2 and equality follows. More generally the same
argument works in any coordinates over F in which the metric
is a scalar multiple of the standard form, if e = 1. The
order of a primitive norm with two unit coordinates is
then one by (1) with all three dᵢ = 1. This last assertion
does require such coordinates.

## 4. A restriction on the high type at order three

At D = 3 let U₁ have height two and put

    γ = residue of (d₂+d₃)/π².

Scale a primitive representative of a ray there to
(πa,1,1+πb). Since e ≥ 2, the terms of Q modulo π³ give

    ā + b̄ = 1 + γ.

Here Q/π² reduces to one. For two neighbouring rays of U₁
their product in Q modulo π² gives b̄ = b̄′, so ā = ā′ too.
Thus a whole connected component has a **single projective
residue modulo π²** in these coordinates.

Scale any member of C as (1+πt₁,1+πt₂,1+πt₃).
If adjacent to even one ray of U₁, perpendicularity modulo
π² requires

    residue of t₂+t₃ = 1 + γ.

This holds across all components of U₁. The sum is independent
of a common rescaling by a unit. The conditions concern an
individual binary place. They give no unconditional restriction
on how many such places F must have.
