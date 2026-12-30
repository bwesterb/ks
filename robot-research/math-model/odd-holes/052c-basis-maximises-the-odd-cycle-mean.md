# An orthonormal basis maximises the mean minimum on odd cycles

For a finite nonempty family S of real unit rays write

    F(S) = 𝔼_p min_{x∈S} (p·x)²,

where p is uniform on the sphere in dimension three. If S contains
an **odd cycle of perpendicularities**, then

    F(S) ≤ F₀ = 1/3 − 2(1−1/√3)/π = 0.0642661579… .              (1)

Equality holds for an orthonormal basis. In particular (1) is sharp
when triangles are allowed as odd cycles. The proof uses a
[five-second integer check](four_rays.py) on four rays. The only
region near equality is handled by hand.

For an uncolourable family of listed real bases, write rₓ for listed
multiplicity. Combining (1) with
[052, inequality (3)](052-odd-holes-after-every-plane-cut.md) gives

    Σ_C max_{x∈C} rₓ ≥ 1/F₀ > 15.56,    hence at least 16,           (2)

where C ranges over the induced odd holes, excluding triangles.
Thus maximum multiplicity 1, 2, 3, 4 or 5 gives at least 16, 8, 6,
4 or 4 odd holes respectively. This improves the average in
[052b §4](052b-pentagons-at-a-base.md) and applies without a bound
on the total number of rays or bases.

## 1. Choosing two edges

Choose any edge X,Y on the cycle. Label each vertex by whichever
of X,Y has the larger absolute inner product with it. Break ties
arbitrarily. Some edge Z,W has equal labels at both ends since
the cycle is odd. Swap X,Y so the label is X and swap Z,W so Z
has the smaller absolute inner product with X. It suffices to
bound F on just these four rays. They may include a repetition.

Take X,Y as the first two coordinate axes, with K the third one.
Orient the axes and Z so its coordinates are nonnegative. Write

    Z = (a,b,g),      W = (c,d,f),
    0 ≤ b ≤ a ≤ |c|,       |d| ≤ |c|,       Z ⊥ W.                 (3)

If Z or W is one of the first two axes, the same inequalities
apply. We first give a direct proof near an orthonormal basis.

## 2. Small tilt of Z from K

Let t = √(a²+b²) and assume t ≤ 1/16. Orient W so c ≥ 0, and put
s = √(1−c²). By Bessel's inequality and (3),

    |f| ≤ t,       t ≤ √2 a ≤ √2 s,       c ≥ √((1−t²)/2).

Use the benchmark frame X,Y,K and partition directions according
to their least absolute coordinate. Let Dₓ denote the event that
X is least, and similarly for Y,K. Write u,v,w for the absolute
coordinates of p. Use **unconditional** integrals, so ∫_{Dₓ} 1 = 1/3.

We need three frame integrals. Take three independent standard
normal coordinates. The direction is uniform and independent
of the squared radius of mean three. Write j(x) = √(2/π) exp(−x²/2)
for the absolute normal density on x ≥ 0, and J for its upper
tail. By integrating the second coordinate above the first,

    3 ∫_{Dₓ} uv = ∫₀^∞ x j(x)² J(x) dx = (1−1/√3)/π = Q,

where the last integration uses (j²)′ = −2xj² and
∫₀^∞ j³ = 2/(π√3). The mean minimum for the frame is

    3 ∫_{Dₓ} u² = ∫₀^∞ x² j(x) J(x)² dx = 1/3 − 2Q = F₀,

by x²j = j−(xj)′ and integration by parts. Finally symmetry gives

    ∫_{Dₓ} (v²−u²) = (1−3F₀)/6 = Q.

On Dₖ use Z in place of K. The mean cost increases by Qt² after
the coordinate signs are averaged. Leave Y on Dᵧ. On Dₓ use
the better of X,W. We show that the gain

    G = ∫_{Dₓ} [u²−(p·W)²]₊

is at least Qt², proving (1).

**Case s ≤ .35.** In averaging over signs, first fix the last
two coordinates and keep just the sign of the first which opposes
their contribution to p·W. Drop the positive part for that sign.
Averaging the absolute transverse contribution over its signs
gives max(|d|v,|f|w). Its integral against u on Dₓ is at least
max(|d|,|f|) Q/3 ≥ sQ/(3√2) by symmetry. Its mean square over
signs is d²v²+f²w², with integral s² times the integral of v²
on Dₓ. Thus

    G ≥ Q s (c/(3√2) − s/2).

For s ≤ .15 the parenthesis exceeds .15, while t² ≤ √2 s/16.
For .15 ≤ s ≤ .35 the parenthesis exceeds .04, so the product
with s exceeds 1/256 ≥ t².

**Case s ≥ .35.** Here c ≥ .70, s ≤ .71, |d| ≥ .98s and |f| ≤ .20s.
Restrict to .30 ≤ u ≤ .50 and u ≤ v ≤ .70. This lies in Dₓ since
2u²+v² ≤ 1. Keep the signs making the first two contributions
to p·W opposite, and average the third sign. Conditional on the
chosen signs, the mean gain is nonnegative and at least

    s [2(.70)(.98)uv − .71(v²+.04−u²)].

Indeed before estimation the expression is
2c|d|uv − d²v² − f²w² + s²u². The joint density of u,v, including
the probability of these relative signs, is 1/(πw) ≥ 1/π.
The positive part of the bracket can be used throughout. Hence

    G ≥ (s/π) ∫_{.30}^{.50} ∫_u^{.70}
                 [2(.70)(.98)uv − .71(v²+.04−u²)] dv du
      = (s/π) · 17663/1875000 > 1/(6·256) ≥ Qt².

This completes the small-tilt case.

## 3. Rational centres and a bound on variation

Parametrise Z by polar angle θ ∈ [0,π/2] and azimuth φ ∈ [0,π/4].
Let A be its unit tangent in increasing θ and let B = Z × A.
For some ψ ∈ [−π/2,π/2], up to the sign of W,

    Z = (sin θ cos φ, sin θ sin φ, cos θ),
    A = (cos θ cos φ, cos θ sin φ, −sin θ),
    B = (−sin φ, cos φ, 0),
    W = A cos ψ − B sin ψ,      N = Z × W = B cos ψ + A sin ψ.

Use the three parameters tan(θ/2),tan(φ/2),tan(ψ/2). They are
in [0,1], [0,√2−1], [−1,1]. At a dyadic box centre all frame
coordinates are rational by the half-angle formula. If the first
parameter is at most 1/32, sin θ ≤ 1/16 and §2 applies.

For a box of side h, join its centre to any point by interpolating
the parameters over unit time. Each angle varies at speed at most
h since the derivative of twice arctan is at most two. The angular
velocity is ω = φ′ K + θ′ B − ψ′ Z. Consequently

    |Z′|² = θ′² + sin²θ φ′² ≤ 2h²,
    |W′|² ≤ |ω|² = φ′² + θ′² + ψ′² − 2 cos θ φ′ψ′ ≤ 5h²,
    |Z′|² + |W′|² ≤ (5 + 2 cos θ − cos²θ)h² ≤ 6h².

In particular the sum of squared displacements |ΔZ|²+|ΔW|² is
at most 6h². We can drop boxes whose centres violate either
a ≤ |c| or |d| ≤ |c| by more than 4h. Indeed the changes are
at most (√2+√5)h and √10 h respectively.

For each p the minimum of the four absolute projections changes
by at most √((p·ΔZ)²+(p·ΔW)²). Apply the triangle inequality for
the mean-square norm and average the two squares. This gives

    √F(box point) ≤ √F(centre) + √2 h.

Thus for h ≤ 1/8 it suffices to check

    F(centre) ≤ .06425 + 2h² − .718h.                              (4)

The right side is below (√.06425 − √2 h)² and .06425 < F₀.

## 4. Checking the centres by integer arithmetic

Apply the wall integral of [052b §4](052b-pentagons-at-a-base.md)
to four distinct rays at a centre. We give the changes here.
For each of the six unordered pairs i,j and each sign ε, let H
be the fraction of the wall p·i = ε p·j where their squared
projections are minimal, measured with the same absolute-coordinate
weight as in 052b. Then

    F = 1/3 − (1/(3π)) Σ_{pairs i,j and ε} √(1−(i·j)²) H.         (5)

Indeed summing the outward derivatives on all regions of the
unit ball gives 8π/3. The outside contributes 8πF and the internal
walls contribute (8/3) times the sum in (5).

On a wall use orthonormal coordinates along i+εj and i×j, in
that order. The slope l of the coordinates, transformed to
l/√(1+l²), is uniform on [−1,1] under the wall weight. Each of the
two remaining rays k rules out an interval where its squared
projection is smaller. Subtract the length of the **union** of
the intervals from two and divide by two to get H.

In detail let V be a common positive denominator, writing

    r = V(i·j),    p = V(i·k),    q = V(j·k),    g = V det(i,j,k).

All are integers. Indeed the four signed minors for triples in
order XYZ, XYW, XZW, YZW are the third coordinates of Z,W and
the first two of N respectively. Set x = V+εr, y = p+εq.
The forbidden inequality on the slope is

    |y + g √(2V/(V−εr)) l| < x,

by taking the two projections of k on the wall coordinates and
scaling so i has first projection x. Thus the endpoints after
the slope transformation are

    d / √(d² + 2V g²/(V−εr)),     d = ±x − sign(g) y.

Use sign(0) = 1 for the limiting case of a full or empty interval.
A zero denominator would require k to coincide with i or j as
a ray. The centres all have distinct rays. In particular θ and φ
are strictly inside the initial angular ranges except for centres
just beyond π/4 in φ, which still lie below π/2. Also cos ψ > 0,
so W has nonzero third coordinate. The proof of (5) permits
intersecting or coincident planes of equality, since an open part
of a wall cannot have three tied distinct rays.

The [checker](four_rays.py) rounds each endpoint outwards at
precision 1/U, U = 2²⁹, by integer square roots and a sign test.
It rounds each square-root prefactor of H downwards at the same
precision. Thus total/(2U²) is a lower bound for the sum in (5).
It requires at least

    (355/113)(.80725 + 2.154h − 6h²),

which gives (4) by π < 355/113. The elementary constants used
above follow for example from 3.1415926 < π < 3.1415927 and
.57735026 < 1/√3 < .57735027. A failed box is halved in each
coordinate. The test stops only when all boxes pass or lie outside
the region needed. Run with standard Python and assertions enabled.

    python3 -B four_rays.py
    [(32, 1562), (64, 37008), (128, 35251), (256, 34518), (512, 12840)]

Each pair is the reciprocal side length and number of boxes
certified at that size. The grid calculation uses exact integers
only. Together with §2 this proves (1).

## 5. Sharpness even among induced pentagons

For completeness the supremum also equals F₀ if the cycle must
be induced and longer than a triangle. Take the five rays

    (1,0,0),  (0,1,0),  (1,0,t),  (−t,−t,1),  (0,1,t)

in that cyclic order, with t > 0. Consecutive rays are orthogonal,
every other pair has nonzero dot product and the rays are distinct.
As t decreases to zero the normalised family approaches the three
coordinate axes with repetitions. Continuity gives the claim.
