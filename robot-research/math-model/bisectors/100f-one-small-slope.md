# A small slope and an isotropic unit

Use the frame F and six marked rays of
[100c](100c-two-algebraic-relations.md),

    X = (0,1,x),   X′ = (0,−x,1),
    Y = (y,0,1),   Y′ = (1,0,−y),
    Z = (1,z,0),   Z′ = (−z,1,0).

The slopes are finite, real and nonzero. Suppose every
required basis except possibly F meets the six rays. Impose
all perpendicularities in the finite family. Take a valuation
v on the slope field with residue characteristic zero,
extended to the coordinates as in 100c. Write a bar for
residue. Put

    L = 1+x²,    M = 1+y²,    λ = 1+z².

**Theorem, by hand.** Suppose uncolourability and

    a = v(x) > 0,    v(y) = v(z) = 0,    c = v(λ) > 0.

Thus z̄² = −1, so [100d](100d-no-real-boundary.md) does
not apply. Write m = v(M).

* If m > 0 then **m = c = 2a**. The residues of M/x²
  and λ/x² are both roots of unity.
* If m = 0 then **ω = ȳ² is a primitive cube root of unity**
  and **2a = nc for an integer n ≥ 2**. The residue K of
  x²/λⁿ satisfies

      K ∈ {1,−1}                if n is odd,
      K ∈ {1,−1,−ω,−1/ω}        if n is even.

In particular K is a sixth root of unity. This complements
[100e](100e-two-small-slopes.md) at places where just one
of the three slopes is small.

## 1. A local pair test

As in [100b](100b-three-rational-slopes.md) adjoin F and the
three bases formed by the marked pairs and their axes. In each
of the other bases a marked ray has two leaves, both with
all coordinates nonzero. It suffices to select independent
rays meeting all these bases. Within a single plane distinct
pairs cannot conflict, by uniqueness of the perpendicular
partner there. Across planes of two perpendicular marked rays
the dot product of leaves is a product of nonzero components
along their common axis.

Suppose m > 0. Call y exceptional if m = 2a and the residue
of M/x² is a root of unity. For finitely many real parameter
pairs with product −M, select a parameter b per pair with
2v(b) ≥ m and add 0 to the selected set. If y is
nonexceptional we can arrange that

    M+x²+xy(b+d)+x²bd ≠ 0                                       (1)

for any two selected entries b,d, even if equal. We can
instead arrange that

    M+x²y²−x(b+d)+x²bd ≠ 0.                                     (2)

Indeed for m ≠ 2a one term in each expression has strictly
lowest valuation. At m = 2a put H equal to the residue of
M/x². For (1) use the residue w of −yb/x. This is zero
unless there is a tie in valuations, when the two possible
values have product H since ȳ² = −1. Dividing (1) by x²
we have to avoid two entries summing to 1+H. This is
possible by the choice rule of 100e §3. For (2) use the
residue of −b/x. Tied values have product −H and the sum
to avoid is 1−H. The same choice rule applies.

## 2. Two isotropic units

First suppose m > 0 and neither y nor z is exceptional.
For z use the definition in §1 with λ,c in place of M,m.
Select e₁,Y′,Z. At the two normals Y,Z′ take leaves

    (1,b,−y),      (1,z,s)

respectively, by (1) for y and z. Include b = s = 0 for
the retained Y′ and Z. Their mutual inner products
are 1+zb−ys, nonzero since both parameters have positive
valuation.

At X,X′ respectively take

    (r,−x,1)     with r ≠ y+xb for all b,
    (r,1,x)      with r ≠ −z−xs for all s,

requiring v(r) ≤ 0. In each plane the product of paired
parameters is −L. A negative valuation is always allowed.
If both parameters are units they cannot both be forbidden,
by (1) applied to their two witnesses. The remaining cross
dot products r−xz+s and r+b−xy are nonzero by valuation.

This gives a colouring, so in the case m > 0 at least one
of y,z is exceptional. We may take it to be z, since swapping
axes 2 and 3 and exchanging partners sends (x,y,z) to
(−x,−z,−y). In particular c = 2a > a.

## 3. Changing the chosen axis

Now allow either m > 0 or m = 0. Select e₃,X′,Y. Write
V = ȳz̄, so V² = −ȳ². Use these leaves and parameters.

| Normal | Leaf | Product in a pair |
|:---:|:---|:---|
| X | R = (r,−x,1) | rr′ = −L |
| Y′ | D = (y,d,1) | dd′ = −M |
| Z | P = (−z,1,s) | ss′ = −λ |
| Z′ | Q = (1/z,1,t) | tt′ = −λ/z² |

Include d = 0 for the retained Y. Put ρ = zr. The product
of paired ρ's reduces to 1. Require v(d) ≥ 0 and s,t ≠ x
for compatibility with X′. The remaining tests are
nonvanishing of

    R·D = yr + 1 − xd,
    R·P = s − x − ρ,     R·Q = t − x + ρ/z²,
    D·P = s + d − yz,    D·Q = t + d + y/z.                     (3)

Suppose c > a. We can choose s,t of positive valuation
avoiding x. Indeed the partner of x has valuation c−a > 0
and is distinct from x by the signs of the real products.

* If m > 0 and y is nonexceptional, choose d by (2). Take
  v(r) ≤ 0 with r ≠ (xd−1)/y for all d. As before a negative
  valuation is allowed, and (2) excludes two forbidden unit
  parameters of product −L. The four remaining expressions
  in (3) are nonzero by valuation.
* If m = 0, choose d of nonnegative valuation with residue
  different from V. Choose ρ of nonpositive valuation,
  avoiding residue 1/V when a unit. Both choices are possible.
  The paired products reduce to V²−1 and 1 respectively,
  and now V² ≠ 1. Then (3) holds by direct reduction, or by
  the unique dominant term for a negative valuation.

Together with §2 this proves the first assertion. In the case
m = 0 we have shown c ≤ a.

## 4. A sixth root from alternating projections

Assume m = 0 and c ≤ a for the rest of the proof. Once more
select e₁,Y′,Z. At X take leaves (r,−x,1) of v(r) ≤ 0,
avoiding residue ȳ if r is a unit. This is possible since
ȳ² ≠ −1. At Z′ take Z_s = (1,z,s) with 2v(s) ≥ c and
include s = 0. These prescriptions are independent,
since r−y and r−xz+s are nonzero.

There remain the stars at X′ and Y. Let P,Q now denote
orthogonal projections to their respective planes. By
[064zh](../island-skeleton/064zh-exact-extension-by-projection.md)
it suffices that every nonempty projection word gives nonzero
inner product between any two prescriptions after projecting
the first. We may take alternating words.

In reduction P erases the third coordinate and Q sends

    (u,w,h)  ↦  (j,w,−ȳj),     j = (u−ȳh)/B,      B = 1+ȳ².

The prescriptions other than Z_s, scaled to first coordinate
one, reduce to (1,0,h) with 1−ȳh ≠ 0. After projection each
becomes a nonzero multiple of e₁ or the reduction of Y′.
These continue projecting to nonzero multiples of these two
rays and have nonzero product with every prescription. By
reversal it remains to test words between Z_s,Z_t.

For k occurrences of Q the product reduces to B^(−k)−1.
If k = 0 only P occurs, and the exact product is

    (λ+x²+xz(s+t)+x²st)/L.

Here λ has strictly lowest valuation since c ≤ a. Thus
uncolourability forces B to be a root of unity. Exchanging
the Y partners replaces y by −1/y, showing that B/(B−1)
is also a root of unity. Under a complex embedding we must
have |B| = |B−1| = 1, hence ω = ȳ² = B−1 is a primitive
cube root of unity.

## 5. Matching leading terms

Return to (3). For nonzero parameters write u ∼ w if u/w
has residue 1 and valuation zero. Consider the set

    E = {u : u ∼ ±x/λʲ for some integer j ≥ 0 with jc < a}.

All its elements have positive valuation. At P and Q choose
a parameter of positive valuation outside E whenever possible.
If this fails, one member belongs to E because the sum of
valuations is c > 0.

If both members belong to E with indices j,k, the paired
product gives

    2a = (j+k+1)c,    jc < a,    kc < a.

These inequalities force j = k. Moreover both paired
products have leading term ±λ, so x²/λ^(2j+1)
has residue ±1. This is the asserted odd case, since c ≤ a.
We can therefore assume that this never happens.

When a positive choice outside E is impossible, take the
partner of the member of E. Every chosen s,t avoids x.
Each choice of nonpositive valuation satisfies

    s or t ∼ ±λʲ/x     for some j ≥ 1 with jc ≤ a.               (4)

Choose d of nonnegative valuation as before. Handle first
pairs of ρ's of unequal valuation. Take the negative
valuation unless that member satisfies (4). In that event
choose its partner, which belongs to E with index j ≥ 1.
Thus each chosen nonunit ρ has valuation strictly below a
and cannot have the same leading term as any chosen s or t.
Both R·P and R·Q are nonzero since 1/z² reduces to −1.
Also R·D is nonzero, by the term yr for negative valuation
and by the term 1 for positive valuation.

If no positive integer ℓ has ℓc = a, then (4) gives no
unit choices. For pairs of unit ρ's avoid residue 1/V,
and for d avoid residue V, exactly as in §3. The tests (3)
continue to hold because parameters s,t of negative valuation
dominate every term involving units or d. Hence we must
have a = ℓc for some integer ℓ ≥ 1.

## 6. The even case

Put u equal to the residue of λ^ℓ/x, so any unit among
the chosen s,t reduces to ±u. To finish (3) it suffices to
avoid the following residues.

* For unit ρ avoid 1/V, u, −u. A pair has product reducing
  to 1, so failure implies u² = ±1 or u² = V².
* For d of nonnegative valuation avoid V, V+u, V−u. This
  allows d = 0 unless u² = V². Otherwise a failure requires
  two forbidden values with product V²−1. Multiplying them
  gives u² = 1, u² = 1/V², or u² ± 2Vu + 1 = 0.

Exchanging the Y partners in this argument replaces V by
1/V with u unchanged. Since V² = −ω ≠ ±1, the last
quadratic cannot hold for both orientations, even with
independent signs. Consequently

    u² ∈ {1,−1,V²,1/V²}.

The set is invariant under reciprocation, and K = 1/u²
for n = 2ℓ. This proves the theorem.
