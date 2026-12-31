# A reference frame improves the worst contact

**Theorem.** A ranking of the rays by a uniform random real frame
can give a strictly smaller worst simultaneous-winner probability
than the ranking by distance to one random pole in
[044](044-simultaneous-winners.md). Here is an analytic proof and
a formula for the effect of each longitude harmonic.

Use a uniform orthonormal frame with pole p and two equatorial axes.
For a ray w set t = |p·w| using unit representatives. Write φ for
the longitude of its equatorial projection, taken modulo π. Choose
an even positive integer m. Rank all rays by the single score

    t + ε h(t) cos(mφ).

Set h equal to one near τ = 1/√(2+(√2−1)²) and zero outside
(τ−0.01,τ+0.01), with 0 ≤ h ≤ 1 and continuous. Take the added
term as zero at a pole. Ties on a fixed finite set have probability
zero. Indeed, almost every pole gives distinct t's and each
difference as the frame spins is a nonzero constant plus a sinusoid.

For any pair of disjoint bases in contact, let Pε(α,β) denote the
probability that both perpendicular ends of the contact win their
respective bases. The angles α,β are those of 044. Write q = π/4.
Then

    sup Pε(α,β) = P₀(q,q) + Cₘ ε² + o(ε²),

    cos ω = −τ²/(1−τ²) = −(2+√2)/4,     λ = −cos(2ω),
    Cₘ = (1−cos(mω)) (cos(2ω)−cos(2mω)) / (π√(1−λ²)).

In particular C₂ ≈ 0.202, C₄ ≈ 0.441 and **C₆ ≈ −0.356**.
The sign at six follows for instance by the cosine recurrence
c₀=1, c₁=cos ω, cₖ₊₁=2c₁cₖ−cₖ₋₁, giving
−0.990 < c₆ < −0.989 and c₁₂ > 0.95 > c₂.
This improves the sharp value P₀(q,q) = 0.031104773… for all
sufficiently small nonzero ε.

The mechanism is a correlation. At the intersection where the two
winners are both undecided, the four relevant longitudes are
equally spaced. The sixth harmonic almost reverses sign at each
step. It tends to resolve one choice in favour of the contact and
the other against it.

## Localising at a double tie

We compute the change for *any* sequence ε tending to zero and
α,β tending to q. We may suppose ε positive by a spin. Use the
contact rays x,y and their common perpendicular z as coordinates.
Reflect the pole into the positive octant and apply the same
reflections to the bases, using ray signs freely. The conditional
spin is still uniform. Either handedness gives the same scores.

Write the pole coordinates as X,Y,Z. In each reflected problem a
mate a of x tends to (y+z)/√2, and a mate c of y tends to
(x+z)/√2. Write

    u = p·(x−a),     v = p·(y−c),     λ' = (x−a)·(y−c)/2 → λ.

The other mates b and d tend to (y−z)/√2 and (x−z)/√2.
At q,q the point u=v=0 in this octant is

    p* = τ (1,1,√2−1).

Use H for the positive half-line indicator and Δ₁,Δ₂ for the
changes of the two winner indicators, perturbed minus original.
In calculating the change of their product, we need Δ₁ only where
y can win before or after perturbation. For Δ₁ to be nonzero, x
is within 2ε in projection magnitude of a mate, and both are
within 0.01+2ε of τ. The mate b cannot be this high in the
positive octant, since at q its magnitude is at most
√(1−X²)/√2. In particular |u| ≤ 2ε.

For specificity restrict to the patch where X and p·a are both
in (0.66,0.70) and p·b is positive. This contains all contributions
in question. Indeed the remaining magnitude in the basis is at
most √(1−2·0.66²) < 0.36. The negative sign of p·b would give
Y at most 0.70/√2 at q, still below the minimum winning projection
1/√3−2ε nearby. On the positive patch the coordinates are all
positive and p·c dominates |p·d|, with a uniform strict margin
for α,β sufficiently near q. Thus the original y indicator is
H(v) there. The same argument applies with x,y reversed.

## Cancellation on each side

The change is the sum of the two single changes, each multiplied
by the other original indicator, and Δ₁Δ₂. Reflect the first
patch by interchanging x and a and fixing b, carrying the random
frame along. The patch and its measure are invariant. This negates
Δ₁ and sends (u,v) to (−u,v−2λ'u). Hence the integral of the first
single change is the integral over that patch of

    Δ₁ [H(v)−H(v−2λ'u)] / 2.

There is a symmetric formula for the second change. All three
integrands now vanish outside |u|,|v| ≤ 4ε. Consequently only a
neighbourhood shrinking to p* matters. The conditional octant area
element in (u,v) tends here to

    (2/π) du dv / |p*·((x−a) × (y−c))|
      = du dv / (π√(1−λ²)),

where a and c on this line are evaluated at the limit.

Put U = u/ε, V = v/ε. At p* define the random spin differences

    A = cos(mφₓ)−cos(mφₐ),     B = cos(mφᵧ)−cos(mφ꜀).

The rescaled Δ₁ tends to H(U+A)−H(U), and similarly for Δ₂.
One can take a continuous local choice of zero longitude near p*
and use the same uniform spin throughout. Bounded convergence
applies on the fixed box with |U|,|V| ≤ 4, since the exceptional
thresholds have measure zero.

Integrating H(V)−H(V−2λU) over V gives 2λU. The zeroth and first
moments in U of H(U+A)−H(U) are A and −A²/2. Thus after dividing by
ε² and removing the common density, the three limits sum to

    E[AB − λ(A²+B²)/2].

## Why six

At p* the four vectors a,x,y,c have equal polar coordinate τ and
consecutive vectors are perpendicular. The successive longitude
steps must therefore be ±ω, with cosine as stated. They cannot
reverse, since each reversal would repeat a vector. Averaging over
the spin gives

    E[A²] = E[B²] = 1−cos(mω),
    E[AB] = −cos(2mω) E[A²].

Also λ = 1/4−1/√2 = −cos(2ω). This proves the claimed coefficient
for every sequence near q,q, independently of the octant.

Finally Pε converges to P₀ uniformly. A change requires some
orthogonal pair to have projection magnitudes within 2ε, an
O(ε) union of spherical bands about the two signed bisectors.
By 044, outside every neighbourhood of q,q the unperturbed
probability is bounded strictly below its maximum. So every
sequence approaching the perturbed supremum to within o(ε²)
must approach q,q. Apply the local calculation to this sequence
for the upper bound and at q,q itself for the matching lower bound.

This proof makes no numerical assertion about a finite choice of
ε. In particular one cannot simply extrapolate the second
derivative to get an integer contact bound.

## How close is six to optimal in this calculation?

Replace cos(mφ) by any real π-periodic trigonometric polynomial
of mean zero and mean square 1/2. Orthogonality under a common
spin makes the new coefficient a convex combination of the Cₘ,
with weights equal to the squared amplitudes. The infimum is

    −2(1−cos(2ω)) / (π√(1−λ²)) ≈ −0.389.

The formula gives the lower bound immediately. It is approached
when cos(mω) approaches −1. Indeed ω/π is irrational. Otherwise
2cos ω would be an algebraic integer as the sum of two roots of
unity, whereas its quadratic norm is 1/2. Thus the even multiples
of ω are dense modulo 2π.

The single sixth harmonic already obtains over 91% of this
limiting improvement at second order. This comparison concerns
the localised perturbation and a fixed polynomial as ε tends to
zero. It leaves finite amplitudes and changes of the latitude
profile open.
