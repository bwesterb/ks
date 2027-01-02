# Rotating sectors extend every prescribed ray through fourteen other bases

**Theorem, by hand.** Fix any unit direction u and any finite
set of real rays in dimension three. There is a random
independent selection containing u, adjoining u if necessary,
such that every ray x satisfies

    Pr(x selected) ≥ (6400/7463) (u·x)².

Here independence excludes perpendicular pairs and we use
unit representatives. The constant is strictly above **6/7**.
In particular for nonnegative weights w, some positive,

    α(w) > (6/7) λmax(Σₓ w(x) xxᵀ).

**Prescribe one.** Suppose t ≤ 14 required bases omit u.
Then an independent selection containing u meets all but at
most one required basis. There is no restriction on the
other bases, on the number of rays or on uncolourability.
In particular **every covered ray at fifteen bases and
every shared ray at sixteen bases occurs in a selection
meeting all but at most one**.

Indeed for each basis the sum of the three squared projections
is one, and its three selection events are disjoint. Thus at
t > 0 the expected number of hits among the t bases is greater
than 6t/7 ≥ t−2. All bases through u are automatic.
The eigenvalue assertion uses a top eigenvector as u and
linearity of expectation.

This raises the thirteen in
[107zi](107zi-a-spectral-bound.md) to fourteen and uses a
different distribution. [039e](../islands/039e-every-direction.md)
gives the stronger geometry of an open 45° cap on at most
fourteen total bases in an uncolourable family. The sectors
below depend on height and need not form a cap.

## 1. The azimuth of a forbidden pair

Include u and exclude all of u⊥. Orient each remaining ray x
to have positive inner product with u. Use its azimuth about u
and its coordinate

    v(x) = log((u·x) / √(1−(u·x)²)).

For a perpendicular pair with coordinates v,w the cosine of
the azimuth difference is −exp(v+w). Thus v+w ≤ 0 and the
shorter circular distance between the azimuths is exactly

    π Q(v+w),         Q(t) = 1/2 + asin(exp t)/π,     t ≤ 0.

The function Q is convex. Consider any tangent line, at a
negative argument. Write it as (t+2s)/p for s,p positive.
Use this function of height to set the fraction of a turn
eligible for selection,

    fₛ(v) = 0                 for v ≤ −s,
          = (v+s)/p           for −s < v ≤ s,
          = 1                 for v > s.

Here 2s ≤ p by evaluating the chosen tangent at zero
and using Q(0) = 1.

Choose an azimuth uniformly. At every height v select the
open sector centred at this same azimuth with half-width
π fₛ(v). At fraction one the whole circle may be used.

The selection is independent. A ray above s cannot have an
eligible perpendicular partner since that partner would have
coordinate below −s. For v,w in the middle range with v+w ≤ 0
the sum of half-widths is

    π (v+w+2s)/p ≤ π Q(v+w).

The two selected azimuths would be closer than this sum.
This argument needs only the tangent inequality.

## 2. Mixing the tangents

Parametrize the tangency point as t = log cos θ, 0 < θ < π/2.
At that point Q(t) = 1−θ/π and Q′(t) = cot θ/π. Consequently

    p = π tan θ,            2s = (π−θ)tan θ − log cos θ.

Since 2 ds/dθ = (π−θ) sec² θ, s runs increasingly from zero
to infinity. Regard p as a function of s, so p(0) = 0 and

    p′(s) = 2π/(π−θ),             2s ≤ p(s) ≤ 4s.

Write g(s) = 1/(1+exp(2s)). This function is convex on the
positive half-line. Mix the sectors with unnormalized mass

    p(s) g″(s) ds,          I = ∫₀^∞ p(s) g″(s) ds.

The total is positive and finite by the linear bounds and
exponential decay. For a coordinate −z ≤ 0 the mass selecting
it, before normalization, is exactly

    ∫_z^∞ (s−z) g″(s) ds = g(z).

This is its squared projection on u. For coordinate z ≥ 0
the mass is

    ∫₀^z p(s) g″(s) ds + ∫_z^∞ (s+z) g″(s) ds
      = 1−g(z) + ∫₀^z (p(s)−2s) g″(s) ds ≥ 1−g(z).

To see the equality, add the mass at −z and use
∫₀^∞ 2s g″(s) ds = 2g(0) = 1. Thus the same lower bound
by squared projection holds on both sides, with an explicit
gain on the higher side.

## 3. Bounding the normalizing constant

Integrate by parts twice using p′(0) = 2, and put
a = θ/(π−θ) so p′ = 2(1+a). We get

    I = 1 + ∫₀¹ H(a) da,
    H(a) = 2/(1+exp Y),        θ = πa/(1+a),
    Y = (π−θ)tan θ − log cos θ.

The endpoint values of H are 1 and 0. We give fifteen
rational bounds to show I ≤ 7463/6400 < 7/6.

**Convexity.** Direct differentiation gives

    Y′ = π² sec² θ / (1+a)³,
    Y″/(Y′)² = −3b² + 2b sin θ ≤ 1/3,
    b = (1+a) cos θ / π.

For H convex it suffices that Y″/(Y′)² ≤ tanh(Y/2).
If Y″ is positive then 2(π−θ)tan θ > 3, so Y > 3/2 and
tanh(Y/2) > 1/3. Otherwise the condition is immediate.

Use the trapezoid upper bound at a = k/16. Here are upper
values for 10000 H(a) in increasing order for k = 1,…,15,

    7228 5081 3481 2318 1491 919 535 289 141 61 22 6 1 1 1.

For direct checks take A = (157/50)/(1+a), x = a A and

    C = 1−x²/2+x⁴/24,         y = A (x−x³/6)/C.

Then C ≥ cos θ by the alternating series and x ≤ θ.
Also y ≤ (π−θ)tan θ by the corresponding sine bound. Each
displayed integer is the ceiling of

    20000 C / (C + Σ_{j=0}^7 y^j/j!).

These fifteen rational comparisons can also be replayed by
`python3 -B sector_bounds.py` using [sector_bounds.py](sector_bounds.py).
Adding 5000 for the endpoints and dividing by 160000 gives
1063/6400. This proves the claimed bound on I, completing
the proof.

## 4. A test after more than one choice

Let an independent selection miss t ≥ 3 bases. For every
slot z in these bases forbidden by at least one choice,
add zzᵀ to D, counting each slot once. The matrix of the
remaining slots is tI−D, with capital I here the identity
matrix. Consequently

    6 λmin(D) ≤ 14−t

suffices to extend the selection to all but one basis.
Use the eigenvalue bound on the remaining rays, weighted
by their available occurrences. Under this condition the
largest eigenvalue is positive and the guaranteed weight
is strictly above t−2. The two-choice angle estimate of
[107zi §2](107zi-a-spectral-bound.md#2-a-test-for-several-prescribed-choices)
still applies.

For a ray-critical KS family this test gives no contradiction
by itself. The control in 107zi has one-miss extensions of
every compatible pair and remains uncolourable.
