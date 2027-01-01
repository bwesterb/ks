# Exact returns when one unit is isotropic

Keep the notation and hypotheses of
[100f](100f-one-small-slope.md). Thus the marked rays are

    X = (0,1,x),   X′ = (0,−x,1),
    Y = (y,0,1),   Y′ = (1,0,−y),
    Z = (1,z,0),   Z′ = (−z,1,0).

All rays are real. Require every perpendicularity and a list
of bases, each meeting these six rays except possibly the
coordinate frame. Write L = 1+x², M = 1+y² and λ = 1+z².
Take a valuation ν with residue characteristic zero. Assume

    a = ν(x) > 0,    ν(y) = ν(z) = ν(M) = 0,    c = ν(λ) > 0.

Write a bar for residue.

**Theorem, by hand.** In an uncolourable family, ω = ȳ² is
a primitive cube root of unity and

    a = ℓc      for some integer ℓ ≥ 1,
    residue of x²/λ^(2ℓ)  ∈  {−ω,−1/ω}.

Thus the ratio of leading terms has to be a **primitive
sixth root of unity**. This eliminates every odd order ratio
2a/c from 100f and both rational possibilities for the
coefficient at even ratios.

The first ingredient is to keep exact real values when
following the chains suggested by 100f §5. This eliminates
false conflicts between the resulting choices. The second
is that certain remaining conflicts have to occur **twice**,
once in each orientation of the Y pair. Comparing them
order by order uses the fact that yz reduces to a number
of degree four.

## 1. Returning to a single plane

By 100f we already have the assertion about ω and 2a = nc
for an integer n ≥ 2. Put ℓ = floor(n/2). Change coordinate
signs so x,z are positive as real numbers. Let

    h = −z² = 1−λ,     v = yz,     V = residue of v.

Then V² = −ω, so V is a primitive twelfth root of unity.
Exchanging the Y partners replaces v by h/v.

Select e₃,X′,Y and use the four remaining planes of 100f §3.
Use r,d as before and combine s,t into a parameter b carrying
a tag P or Q. Write g = z at P and g = −1/z at Q. The leaves
and paired products are

    R(r) = (r,−x,1),       rr′ = −L,
    D(d) = (y,d,1),        dd′ = −M,
    B(b) = (−g,1,b),       bb′ = −(1+g²).

Include R(0),D(0) for X′,Y. Within any one plane the
perpendicular partner is unique, and across P,Q the
leaf dot product is the product of the b parameters.
The remaining exclusions are

    b ≠ x+gr,      d ≠ gy−b,      yr+1 ≠ xd.                    (1)

Start with r₀ = 0. At each step choose either tag, appending
the following two values to the chain,

    bⱼ = −(1+g²)/(x+grⱼ₋₁),
    rⱼ = Lg/(x−bⱼ)
       = Lg(x+grⱼ₋₁)/(1+g²+x²+xgrⱼ₋₁).                          (2)

Indeed bⱼ is the partner of the forbidden x+grⱼ₋₁.
In turn rⱼ is the partner of the r forbidden by bⱼ.
Use **all** chains up to j = ℓ. They need not occur as
actual bases. They are lists of possible forced choices.

Two simple facts make these lists usable.

* Every rⱼ lies in the real open interval (−x/z,xz) and
  every bⱼ is negative. In that interval x+gr is positive
  for both tags. For P the return in (2) is increasing and
  fixes xz, and for Q it is increasing and fixes −x/z.
  Their signs are positive and negative respectively.
  Thus no listed bⱼ conflicts with any listed rᵢ, and
  two listed r values cannot have product −L.
* We have ν(bⱼ) = jc−a and ν(rⱼ) = a−jc. For j = 1
  use r₀ = 0. Later ν(rⱼ₋₁) < a, so the first denominator
  has valuation a−(j−1)c. In the second one bⱼ dominates x.
  Inductively bⱼ has the same leading term as ±λʲ/x and
  zrⱼ as ±x/λʲ, using z̄² = −1.

## 2. Choosing leaves up to the last step

In each P or Q pair take a parameter of positive valuation
avoiding all x+grⱼ, including j = 0, whenever possible.
If this fails, take the other parameter. Indeed the pair
has product of valuation c, and both cannot be forbidden
since forbidden values are positive real numbers. Any
nonpositive-valuation choice made this way is a listed bⱼ
with 1 ≤ j ≤ ℓ. A conflict with rℓ would instead give its
partner valuation (ℓ+1)c−a > 0. Thus the chosen parameters
avoid all the indicated values.

For R pairs of unequal valuations take the negative valuation
unless forbidden by a chosen b. Such a conflict uses a
negative-valuation b, hence the other r in the pair is
listed in (2) and is compatible with every chosen b.
For R pairs of units avoid residue 1/V for zr. This is
possible since paired zr values have product reducing to 1
and V² ≠ 1. It ensures yr+1 ≠ xd for **every** d of
nonnegative valuation. That inequality is automatic for
nonunit r under the same restriction on d.

For odd n there are no unit choices of b, so every chosen
unit r works. Take d of nonnegative valuation avoiding
residue V. This is possible since the paired product reduces
to V²−1. It gives (1), a contradiction. Hence n = 2ℓ.

Put U = λ^ℓ/x and write u for its residue. By 100f it remains
to exclude **u² = ±1**. Assume this from now on.

* Unit choices of b are among the final bℓ. A conflicting
  unit r has a listed partner with zr reducing to ±1/u.
  This differs from 1/V. Thus the partner meets the residue
  condition, and by §1 is compatible with all the b choices.
* For d of nonnegative valuation avoid residue V and the
  actual values gy−bℓ of both tags. The latter have residues
  V±u, so d = 0 remains allowed. All of (1) now holds if
  these choices are possible.

A failure for d requires two forbidden units with product
reducing to V²−1. One factor V is impossible, since the
other residue would have to be V−1/V. Two equal factors
V±u would give u² ± 2Vu + 1 = 0, impossible for u² = ±1
and V of degree four. Opposite signs give V²−u². It follows
that u² = 1 and two actual final choices bᵢ,bⱼ of opposite
residues must satisfy

    (Aᵢv−bᵢ)(Aⱼv−bⱼ) = −M,                                    (3)
    A = 1 at P,     A = 1/h at Q.

Here and below the indices name complete chains of length ℓ.
Equation (3) must hold also for some pair of chains with
v replaced by h/v. The chains in the two equations may
be entirely different.

## 3. Comparing the first coefficients

Use O(λᵏ) for valuation at least kc. Each final value has
the form

    bᵢ = σᵢ U Fᵢ(λ,U⁻²),     σᵢ = ±1,

with Fᵢ rational over the integers, regular near (0,1) and
Fᵢ(0,K) identically 1. The denominators may be taken to
reduce to ±1. To see this put K = U⁻², W₀ = 0 and
Wⱼ = λʲzrⱼ/x. The two returns of (2) become

    P   H = Wⱼ₋₁ + λ^(j−1),      Wⱼ = −LhH/(1+K λ^(2ℓ−j) H),
    Q   H = Wⱼ₋₁ + h λ^(j−1),    Wⱼ =  LH/(1−K λ^(2ℓ−j) H).

Here L = 1+K λ^(2ℓ). In the last step the parameter b
equals −U/H at P and U/H at Q. Every H reduces to ±1.

Write δᵢ = 0 at P and 1 at Q, so Aᵢ = 1+δᵢλ+O(λ²).
Expanding (3) with M = 1−v²/h gives

    1+bᵢbⱼ − v(Aᵢbⱼ+Aⱼbᵢ) + v²(AᵢAⱼ−1/h) = 0.                  (4)

Since σⱼ = −σᵢ and Fᵢ = 1+O(λ), we get U² = 1+O(λ).
Thus we may write Fᵢ = 1+pᵢλ+O(λ²) with pᵢ an **integer**,
by the recurrence above. Taking the residue of (4) at
first order gives

    residue of (U²−1)/λ = A + B V + D V²,

    A = −pᵢ−pⱼ,
    B = −σᵢu (pᵢ−pⱼ+δⱼ−δᵢ),
    D = δᵢ+δⱼ−1.

The other orientation gives A′ + B′/V + D′/V² for the
same residue. Since V²+1/V² = 1 and 1,V,1/V,V² are
linearly independent over the rationals, we obtain

    B = B′ = 0,     D = −D′,      A−A′ = D′.

If D = ±1, each pair has equal tags within that pair.
Then B = B′ = 0 makes A,A′ even, impossible. Therefore
both pairs have one P and one Q.

## 4. Comparing all orders

For either pair put

    G = 1+bᵢbⱼ,     J = Aᵢbⱼ+Aⱼbᵢ.

Now (4) reads G = vJ, or G′ = (h/v)J′ in the other
orientation. As rational functions of λ,U the two G's
equal 1−U² plus λ times a regular function near (0,u).
The two J's have a factor λ there.

Suppose U = P(λ)+O(λᵏ) for a rational-coefficient polynomial
P with P(0) = u, k ≥ 1. This holds initially for P = u.
Substituting P for U changes J by O(λ^(k+1)), and changes
G by 2u(U−P)+O(λ^(k+1)). The same holds for the other
orientation. We show inductively that J,J′ are O(λᵏ),
also true initially.

Expand the rational functions with U replaced by P to order
k. Since G,J,G′,J′ are all O(λᵏ), the two equations give

    2u(U−P)/λᵏ = b − v f + O(λ)
                = b′ − (h/v) f′ + O(λ)

with rational coefficients. Here f,f′ are the coefficients
at order k of the substituted J,J′. Reduction and linear
independence of 1,V,1/V force f = f′ = 0 and b = b′.
Thus J,J′ are O(λ^(k+1)), and adding bλᵏ/(2u) to P
completes the induction.

Hence J = 0. Indeed λ is transcendental over the rationals
by ν(λ) > 0 and residue characteristic zero. By
[100c](100c-two-algebraic-relations.md) the slope field
is algebraic over ℚ(λ). A nonzero algebraic element over
this field cannot be O(λᵏ) for every k, as the constant
term of its minimal polynomial would have strictly lowest
valuation.

Now G = 0 as well. If i has tag P and j tag Q then
bⱼ = −bᵢ/h and bᵢ² = h = −z². This is impossible in
the original real coordinates, proving the theorem.
