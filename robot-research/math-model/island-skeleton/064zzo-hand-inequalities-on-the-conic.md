# Hand inequalities on the conic

This replaces **every** coefficient check in §7 of
[064o](064o-three-points-on-one-conic.md), the case where
the two interiors project perpendicularly at all three
blockers. Use §§1–6 there with the following elementary
proofs of the stated inequalities. The proof of G is a
single identity. For F we compare the two terms separately.

Throughout, write ℓ for the parameter l in that note, and put

    A = a/s,      B = b/s,      r = s²,
    m = (ℓ+r)/(1+r),      n = m−1,      ℓ = m+nr ≥ 5.

Thus A,B,r,n are positive. All checks use B ≥ m, but
the bound on A changes after §1.

## 1. The gap in 064o §3

Here A ≥ m/ℓ. Recall

    J = C(a,b)/Y,       Y = nr(1+A)(1+B),
    D₀(X) = J(m+X²)−(a−X)(b−X),
    C(a,b) = (ℓ−1)(1+ab)+(1+a²)(1+b²).

Set

    P = r(m²+n²r)A²−mnr A+m²,
    Q = mr A²−nrℓ A+mℓ.

Then

    Y r D₀(−ℓ/s) = (1+r)[r B² P − (nr B−m)Q],
    P−Q = nr(1+A)(ℓ A−m) ≥ 0.

The discriminant of P in A is negative. If nr B ≥ m
we therefore have

    r B² P − (nr B−m)Q ≥ [r B(B−n)+m] P > 0.

Otherwise nr < 1 and ℓ < m+1. The discriminant of Q
is rℓ(n²rℓ−4m²) < 0 since n²rℓ < n(m+1) < m².
Thus Q > 0 and again r D₀(−ℓ/s) > 0.

For the other inequality set X = r A, Z = r B. From
the one just proved,

    (ℓ²+mr)[2ℓ(J−1)−X−Z] > (ℓ²−mr)(X+Z)+2ℓXZ−2ℓmr.

The right side increases in both variables on
X ≥ mr/ℓ, Z ≥ mr. At the two lower bounds it equals
mr(ℓ−1)(ℓ²+mr)/ℓ > 0. This proves both inequalities.

## 2. The range after the gap

For all remaining checks we have

    0 < A ≤ m/ℓ,       B ≥ m,       r² ≤ ℓ.

Consequently r ≤ m, ℓ ≤ m² and m ≥ √5. In particular
r A ≤ rm/ℓ ≤ 1. Recall

    h = (1+ab)/(b−a),       k = (ℓ+ab)/(b−a),
    p = (1+a²)/(ℓ+a²),      q = (1+b²)/(ℓ+b²).

For G of 064o §4 subtract the right side from the left.
The result is

    C(−s,b)(ℓ+a²) − (ℓ−1)(s+a)(b−a)(sb−1/p)
        = C(−s,a) C(a,b)/(1+a²) > 0,

where C(−s,a) > 0 by r A ≤ 1.

## 3. Inequality F

We need

    C(−s,a)(b²+1/p) > (ℓ−1)(s+h)(s+b).

Put

    D = C(−s,a)/(1+r) = m−nr A+r A².

Since 2A ≤ 2m/5 < n, D is decreasing in A. At the
upper bound A = m/ℓ it equals m³(1+r)/ℓ².

Divide the desired inequality by 1+r and use

    (ℓ−1)(s+h)(s+b)/(1+r) = n(1+B)[r(1+A)+(1+r A²)/(B−A)].

### The term D b²

It suffices to show D > n(1+B)(1+A)/B². The right
side is at most (1−1/m²)(1+m/ℓ), and

    m³(1+r)/ℓ² − (1−1/m²)(1+m/ℓ)
        = (m−r)(n−m/ℓ)/ℓ + (1+m/ℓ)/m² > 0.

### The term D/p

Use 1/p > ℓ/(1+r A²) and

    n(1+B)/(B−A) ≤ n(1+m)/(m−m/ℓ) = ℓ(m+1)/[m(1+r)].

Thus D/p > n(1+B)(1+r A²)/(B−A) follows if

    m/√(m+1) > (1+r A²)/(1+r/ℓ),

by the lower bound on D and m(1+r) = ℓ+r. But

    (1+r A²)/(1+r/ℓ) ≤ 1 + nr(m−r)/[ℓm(1+r)]
                       ≤ 1 + (1−1/ℓ)/4

since r/(1+r)² ≤ 1/4. For m ≥ 3 the left side of the
required comparison is at least 3/2 and the right side
below 5/4. For √5 ≤ m < 3 the right side is below 11/9
by ℓ ≤ m², and √5/√(1+√5) > 11/9. This proves F.

## 4. The condition qhs ≥ 1

For H of 064o §5 we prove r > 1 whenever qhs ≥ 1.
Suppose r ≤ 1, so m ≥ 3. Increase A to m/ℓ, increasing h.
At this upper end the sign of 1−qhs is the sign of

    ℓ [(B−A)(ℓ+r B²) − (1+r B²)(1+r A B)]
       = r(m−r)B³ − r(m+ℓ)B² + (ℓ²−mr)B − ℓ(m+1).

The cubic is increasing on B ≥ m since ℓ ≤ 2m−1 and
3(m−r)B ≥ 2(m+ℓ). Its value at m is

    (m²−mr−m−1)(m²r+ℓ) > 0.

Thus for I and J we can use r > 1. Set

    a₀ = (b−qs)/(1+bqs).

### Inequality I

We need a₀b > 1, or r B²−1 > 2r B q. Since q < 1
it suffices that r m(m−2) > 1. For r ≥ √5 use m ≥ r
and 5(√5−2) > 1. For 1 < r ≤ √5 use m ≥ (5+r)/(1+r).
The resulting lower bound

    r(5+r)(3−r)/(1+r)²

is decreasing to the same value at √5. Its derivative
has numerator −r³−3r²−19r+15 over (1+r)³.

### Inequality J

Recall u = (hb−q)/(qk+b), and let u(a₀) denote its
value after replacing a by a₀. Substituting gives

    u(a₀)/s = (B−q²)/[1+r B q(2−q)].

We need this to exceed (1+r)/(ℓr+1) = 1/T, where

    T = 1+nr,       P = r/T,       d = 1−q = (ℓ−1)/(ℓ+r B²).

We have T ≥ 3 from n ≥ 4/(1+r), and P < 3/5. Indeed
1/P = n+1/r is at least 6/√5−1 > 5/3. To see the
minimum use n ≥ 4/(1+r) for r ≤ √5 and n ≥ r−1
for r ≥ √5.

Subtract the denominator divided by T from the numerator.
Since B P ≥ m P > 1 the difference satisfies

    B(1−P) − 1 − 1/T + 2d + (BP−1)d² > (2/5)B − 4/3 + 2d.

The lower bound increases with B. Indeed q > 2/3 since

    r B² + 3 − 2ℓ ≥ r(m²−2m+2) + 3−2m ≥ (m−2)²+1.

Hence

    −2 d′(B) = 4r B q(1−q)/(1+r B²) < 8/(9√5) < 2/5.

At B = m we have d ≥ (m−1)/m². Holding m fixed,
n(1+r)/(m+nr+r m²) decreases with r, so use r ≤ m.
Finally

    (2/5)m − 4/3 + 2(m−1)/m² > 0

at m = √5 and the expression is increasing thereafter.
This proves J and completes the hand proof.
