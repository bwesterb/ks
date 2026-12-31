# Two uses of the same selected ray

This note gives the extremal calculation for
[088e](088e-sharp-four-bases.md). Use unit representatives
of real rays in dimension three. Fix a unit pole h and write
c(v) = (h·v)². Take the three bases

    (n₁,v₁,y₁),      (n₂,v₂,y₂),      (u₁,u₂,w)

with the four contacts

    x ⟂ n₁,n₂,       y₁ ⟂ u₁,       y₂ ⟂ u₂.

If x is selected and v₁,v₂,w are forbidden, the two yᵢ
are forced and the third basis is blocked.

**Theorem, hand proof.** The minimum over these configurations of

    max{ (1−c(x))/2, c(v₁), c(v₂), c(w) }

is D = 0.149033070856… defined in §2. There is also the useful
variant that **if x ⟂ w**, the maximum of the first **three**
terms is at least 2/13. No distinctness between bases is needed
for the inequalities.

## 1. An inequality with free parameters

For a ray z let P(z) = (h·z)z. Write

    A = h−P(x),   W = P(w),   Uᵢ = P(uᵢ),
    aᵢ = P(nᵢ),   bᵢ = P(vᵢ),     H = ‖A‖²,   J = ‖W‖².

Take M > 1/4 and arbitrary real r,p. Put

    Z = rA + (1−r)h,                   R = 4M−1,
    α = p−Mp²/R,   β = (1−2M)p/R,      γ = 2M/R.

Then

    M Σ c(vᵢ) ≥ α(1−J) + β (h−W)·Z − γ ‖Z‖².                 (1)

To see this omit the subscript i. The contacts give

    a² = a·Z,      a·b = 0,       U² = U·(a+b),

where a vector squared denotes its squared norm. Hence M b² equals

    a² + a·b + M b² − a·(Z+pU) − b·pU + p U².

Minimise this quadratic over arbitrary a,b with U,Z fixed.
The minimum is α U² + β U·Z − (γ/2) Z², attained exactly when

    pU = a + 2M b,          Z = a + (1−2M)b.                    (2)

Sum over the two branches to get (1).

For the variant x ⟂ w, take M = 3/4, p = 4/3, r = 1.
Then W·A = J ≤ H and (1) gives

    (3/4) Σ c(vᵢ) ≥ (2/3)(1−J) − (H−J)/3 − 3H/4
                   ≥ 2/3 − (17/12) H.

Thus if H ≤ 2d and c(vᵢ) ≤ d we need d ≥ 2/13.

## 2. Definition of the sharp constant

The following parameters describe an equality in (1). For
1.34932 ≤ l ≤ 1.34933 put

    z = (l−1)/(2l−1),
    u = (2−z²+√((2−z²)²−4z²l²))/2,
    p = (u+l²)/(u+l),       D = (u+l²)/(u+l²+2(u+l)²).

Choose l to solve

    2/p − 1 + D − z(u+l)/u = √((1−D)(1−2D)/2).               (3)

Such an l exists by continuity. For ease of checking, these
bounds follow by substitution and squaring positive quantities.
The last column is the left side minus the right side of (3).

| l | u between | Difference in millionths |
|---:|:---|:---|
| 1.34932 | 1.91755560 and 1.91755562 | 4 and 5 |
| 1.34933 | 1.91755216 and 1.91755217 | −11 and −9 |

The expression for u decreases throughout the interval, giving
1.91755 < u < 1.91756 and 0.14903 < D < 0.14904.
Any solution gives the same D by the extremal proof below.
Numerically l is about 1.349322976799.

Use (1) with this p and

    M = l/2,       r = (1−uD+(l−1)D)/(1−2D).

In particular 1 < r < 2, γ > 0, β < 0 and α+β > 0,
directly from the ranges above.

## 3. Why the symmetric case suffices

Both A and W are projections of h. Thus h·A = H and
h·W = J. By resolving perpendicular to h,

    A·W ≥ HJ − √(H(1−H)J(1−J)).

Since β < 0, the right side of (1) is bounded below by

    [α+β(1−r+rH)](1−J) + βr √(H(1−H)J(1−J))
                   − γ [(1−r)² + r(2−r)H].                      (4)

Each term is nonincreasing in H and J on [0,1/2]².
In particular the square bracket on the first line is positive
because α+β > 0. If H ≤ 2D and J ≤ D, (4) is at least its
value at H = 2D and J = D. We now show that this value is
exactly 2MD by attaining equality everywhere. This also proves
the lower bound of the theorem.

## 4. Attainment

Use an orthonormal frame e,f,h. Set

    x = √(2D)e + √(1−2D)h,       w = √(1−D)e + √D h,
    u₁,u₂ = (−√D e ± f + √(1−D) h)/√2.

Then H = 2D, J = D, and the components of A,W orthogonal
to h are opposite in direction. In particular (4) is exact.
With signs matching the uᵢ define

    aᵢ = (u/2) A ± √(u(2−u)D/2) f,
    bᵢ = (pUᵢ−aᵢ)/l.

Again omit the subscript. We have a ⟂ x and a² = a·h = uD.
The f component of a is z times that of pU, by

    u(2−u) = z²(u+l²),         1−D = 2D(u+l)²/(u+l²).

Taking the dot product gives

    a·U = (uD/2)[1−D+√((1−D)(1−2D)/2)] + z p(1−D)/4
        = uD/p,

using (3). Therefore a ⟂ b. Also b² = b·h = D, by the
formulas for p,D. Take nᵢ along aᵢ and vᵢ along bᵢ.
These are their actual projection vectors P(nᵢ), P(vᵢ).
Complete with yᵢ perpendicular to both. Since pUᵢ = aᵢ+l bᵢ
this makes yᵢ perpendicular to uᵢ as required.

For the other equality in (2), a+(1−l)b has no f component
by the choice of z. Write it in the basis A,h. Its coefficients
sum to one by taking the dot product with a. Its dot product
with h is uD+(1−l)D, so the coefficient of A is r.
This proves (2) and completes the calculation.
