# Exactly two basis partitions at every size from nine onwards

**Theorem.** A set of 3m distinct real rays in dimension
three can have two different partitions into bases if and
only if **m ≥ 9**. For every such m it is possible to have

* exactly two partitions with no common basis,
* exactly 2m geometric bases and no further perpendicular pairs,
* a connected cubic dual, with incidence row rank 2m−1
  over every field.

Thus the binary dependence of size 18 in
[057zzam](057zzam-minimum-even-bases.md) starts a sequence
containing **every even size at least 18**. The resulting
systems are all properly three-colourable.

The lower bound follows from 057zzam by deleting the
common bases. The case m = 10 is supplied by any of the
three examples in [057zzas](057zzas-two-partitions.md).
Here is a uniform hand construction for all the other
sizes, extending the rotation in
[057zzan §1](057zzan-moving-twenty-seven.md).

## 1. Three shifts

Take 0 < p < q < s < m/2 with p+q+s = m as follows.

| m | p | q | s |
|---|---:|---:|---:|
| 4r | r | r+1 | 2r−1 |
| 4r+1 | r | r+1 | 2r |
| 4r+2, r odd | r | r+2 | 2r |
| 4r+2, r even | r−1 | r+3 | 2r |
| 4r+3 | r | r+2 | 2r+1 |

Put α = pπ/m, β = qπ/m, γ = sπ/m and use

    x = cot α,      y = cot β,      u = cot γ.

Since the angles sum to π, xy + yu + ux = 1. Take a unit
vector z with positive coordinates and squared entries
(xu,xy,yu). Let R rotate through 2π/m about z by the
right-hand rule. Write Aᵢ,Bᵢ,Cᵢ for the rays of the three
columns of Rⁱ, indexing everything modulo m.

The three positive axial heights are distinct, and each
orbit has m members. Rodrigues' rotation formula as in
057zzan gives exactly two shifts for perpendicularity
from A to B. The shifts are 0 and p since z₁z₂/z₃ = x.
Likewise B to C uses 0,q and C to A uses 0,s. Thus the
cross-orbit edges are precisely those from

    Uᵢ = (Aᵢ, Bᵢ, Cᵢ),         Vᵢ = (Aᵢ, Bᵢ₊ₚ, Cᵢ₊ₚ₊q).

## 2. No pair in one orbit is perpendicular

For squared axial height t in an orbit, we would need

    cos(2kπ/m) = −t/(1−t).

Write δ = π/2−γ. The three possible positive ratios
t/(1−t), in descending order, are

    cos α cos β / sin δ,
    sin δ cos α / cos β,
    sin δ cos β / cos α.

For example 1−xy = cos γ/(sin α sin β), giving the
first expression. We show the first exceeds one and
the two smaller ones miss the magnitudes of all negative
cosines in the regular m-gon.

For m divisible by four we have α = π/4, β = π/4+δ
and δ = π/m ≤ π/12. The first ratio exceeds one since
cos α cos β ≥ √2/4 > sin(π/12). The second is

    sin δ / (cos δ − sin δ) < sin(2δ)

by cos(2δ) > sin(2δ). The right side is the smallest
magnitude of a negative cosine here.

In the other cases δ = π/(2m) for odd m and π/m for
even m. The two smaller ratios lie strictly on opposite
sides of sin δ. Every negative cosine magnitude is
either sin δ or at least sin(3δ). Indeed, measuring
past π/2 in units of δ up to π, the possible positive
distances start at 3 and increase by 4 for m ≡ 1
modulo four. They start at 1 and increase by 4 for
m ≡ 3, or by 2 for m ≡ 2.

Apart from m = 18 the table gives α ≤ π/4 and
β ≤ 3π/8. Also δ ≤ π/14 < 1/4. Hence

    cos α cos β > (2/3)(3/8) = 1/4 > sin δ,
    cos α / cos β < 8/3 < 11/4 < 3−4 sin² δ
                                   = sin(3δ)/sin δ.

This settles the three ratios. For m = 18 the angles
α,β,γ are 30°,70°,80°. The first ratio becomes
√3 cos(10°) > 1, the second is √3/(4 cos(10°)) < 1/2
and sin(3δ) = 1/2. This also suffices.

## 3. Connectedness and the exact counts

The cubic dual has U and V as its two sides. From Uᵢ
one can reach Uᵢ₊ₚ and Uᵢ₊ₚ₊q via Vᵢ. The table gives
gcd(m,p,q) = 1, so it is connected. Its line graph is
the full perpendicularity graph by §§1–2. Every triangle
comes from one vertex since the dual is bipartite.

A partition into bases chooses exactly one endpoint
of every dual edge, giving just the two sides. A linear
relation between the incidence rows takes opposite
coefficients along every dual edge. Thus there is exactly
one independent relation over any field. Finally colouring
by orbit gives a proper three-colouring.
