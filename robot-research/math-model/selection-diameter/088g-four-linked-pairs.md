# Four linked pairs in the five-basis cap problem

**Hand lemma.** Let h be a real unit pole in dimension three. Put

    F = 1/√5,       D = 1−2F,       τ = (√5−1)/2,       γ = √(D/F).

Thus τ² = 1−τ and γ² = τ³. Write H(x) = h·x / √F for unit
vectors. Choose signs with H nonnegative unless specified.

A pair ij consists of perpendicular rays i,j with the remaining
basis member m **low**, meaning |H(m)| < γ. Write ij as a
contact if we require only perpendicularity. The following two
patterns on ten distinct rays from [027g](../zero-arcs/027g-five-contexts.md) are
impossible.

| Pattern | Pairs | Contacts |
|---|---|---|
| 11 | 01, 23, 45, 67, 89 | 02, 04, 16, 18, 27, 35, 39 |
| 15 | 01, 23, 45, 67, 89 | 02, 04, 16, 27, 35, 48, 79 |

The first four pairs have the same contacts. The last pair
prevents choosing 1,3 together in pattern 11, or 4,7 together in
pattern 15.

## 1. A low slot opposite two blockers

Suppose a,b are perpendicular to different members of a pair.
Put t = a·b and assume t ≥ 0. We claim

    H(a)+H(b) ≤ 2√(√5−1) < 2.224,
    H(a)+H(b) ≤ 2+τ−t−max(0,t−τ)².                            (1)

For the proof use actual unscaled coordinates. Take m the low
third slot. The m coordinates λ,μ of a,b have product t.
Set S = |λ+μ|, so S ≥ 2√t and λ²+μ² = S²−2t. Then

    h·(a+b) ≤ δ S + √(1−δ²) √(2+2t−S²),      δ = |h·m| < √D.

Alternatively bound the last radical by √(2−S²/2). Cauchy
now gives h·(a+b) ≤ √(2+2D), proving the first estimate
after dividing by √F. It implies the second when t ≤ 0.39.

For t ≥ 0.39 we have S² ≥ 4t > D(2+2t). In the displayed
bound the maximum occurs at the upper limit δ = √D and the
smallest S = 2√t, by differentiation. Thus

    H(a)+H(b) ≤ f(t) = 2γ√t + 2√(1−t).

The function is concave, with f(τ) = 2 and f′(τ) = −1.
On t ≥ τ it has second derivative below −2 in the interior
since (1−τ)^(−3/2) > 4. This proves (1).

## 2. Common coordinates

Use e = 0 and f = 2 as the first two vectors of an orthonormal
basis e,f,n. Both e and f have H below one. Indeed e is perpendicular to
2 and 4, so selecting e forces selection of 3 and 5.
These forced choices are perpendicular. Apply
[088b (3)](088b-sharp-three-bases.md#1-two-perpendicular-choices-with-a-common-blocker)
to e with these two choices. The two remaining slots are low,
so 1−(h·e)² + 2D > 3−√5, giving (h·e)² < F. Here e is distinct
from 3,5 as in the patterns of 027g. Likewise f is perpendicular
to 0,7 and the choices 1,6 are perpendicular.

Set

    A = H(e) = 1−u,    B = H(f) = 1−v,    C = H(n) > γ,
    H(1) = 1+r,        H(3) = 1+s.

Since 01 and 23 are pairs,

    r > R = √(2−A²)−1 > 0,     s > S = √(2−B²)−1 > 0.          (2)

Write the rays at 1,3 as

    1 = f cos x + n sin x,       3 = e cos y + n sin y.

Both sines are positive. For example n lies in the span of 1
and the low slot at 01. As C > γ, its coefficient at 1 must
be positive. If B > γ then cos x is positive by the same
argument. Likewise A > γ implies cos y positive.

## 3. Pattern 11

The two blockers 1,3 at 89 have positive product sin x sin y.
By (1), r+s < 0.224. Thus u,v < 0.3 by (2), and cos x, cos y
are positive. The following estimates hold on 0 ≤ u ≤ 0.3,

    R ≥ 0.76u ≥ τ(1−√(1−2u)).

Indeed (2−u)/(1+√(1+2u−u²)) > 0.76 and
2τ/(1+√(1−2u)) < 0.76 by evaluating at 0.3. Apply the same
bounds to S,v.

At 67 the two blockers f,1 have dot product cos x.
By (1), cos x ≤ τ+k where k ≥ 0 solves k+k² = v.
It follows that

    sin²x ≥ 1−(τ+k)² = τ−v−(2τ−1)k ≥ τ(1−2v).

Similarly at 45 use e,3 to get sin²y ≥ τ(1−2u).
Consequently

    sin x sin y ≥ τ√((1−2u)(1−2v)) ≥ τ−R−S > τ−r−s.

This contradicts the second estimate of (1) at 89.

## 4. Pattern 15

We need an upper bound in place of the lower bound in §3.
We claim

    sin²x ≤ τ + 2τ R + 2S,     sin²y ≤ τ + 2τ S + 2R.            (3)

Prove the first by writing sin²x = τ+z with z ≥ 0, the
other case being immediate. Expanding n using 1 and the low
slot at 01 gives

    C ≥ (1+R)√(τ+z) − γ√(1−τ−z) > 0.

The function g(q) = √(q(1−q)) has g(τ) = γ, g′(τ) = −γ/2
and g″(q) ≤ −2 in the open interval. Hence

    g(τ+z) ≤ γ − γz/2 − z².

Squaring the lower bound for C and using this estimate in the
cross term, with C² = γ²+2R+R²+2S+S², gives

    2τ R+τ² R²+2S+S² ≥ z(1+(2+γ²)R+R²)+2γ(1+R)z²
                     ≥ z+z²/4.

Thus z ≤ 2τ R+2S. The second inequality follows by symmetry.
Taking the arithmetic mean in (3),

    sin x sin y ≤ τ + (R+S)/τ.                                (4)

Write 4 and 7 as f cos z + n sin z and e cos w + n sin w,
respectively. Let

    λ = 3·4 = sin y sin z,    μ = 1·7 = sin x sin w,
    t = 4·7 = sin z sin w.

Here the digits denote the unit vectors. Both λ and μ are
positive. Indeed 3 is perpendicular to 5, so it lies in the
span of 4 and the low member of 45. Since H(3) > 1, the
coefficient λ must be positive. Likewise for μ. Thus t > 0.

The same expansion and the tangent to the radical at λ = τ
give

    1+S < H(3) ≤ λ H(4) + γ√(1−λ²)
                ≤ λ H(4) + (1−τ) − τ²(λ−τ).

It follows that H(4) ≥ τ² + (τ²+S)/λ. Similarly
H(7) ≥ τ² + (τ²+R)/μ. Applying (1) at 89 gives

    (τ²+S)/λ + (τ²+R)/μ + t ≤ 3τ.

By arithmetic and geometric means, since λμ = t sin x sin y,

    sin x sin y ≥ (τ²+S)(τ²+R)/τ³ > τ + (R+S)/τ,

where R,S are both positive. This contradicts (4) and completes
the hand proof.
