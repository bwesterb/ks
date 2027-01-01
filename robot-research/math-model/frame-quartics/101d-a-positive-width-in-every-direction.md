# A positive width in every direction through 31 rays

**Theorem, computer-assisted.** Keep the assumptions of
[101b](101b-the-axial-quartic-through-thirty-one.md).
In an uncolourable family of at most 31 distinct real rays,
for every unit vector p,

    max_B K(B) − min_B K(B) ≥ 10⁻¹²,     K(B) = Σ_{x in B} (p·x)⁴.

The maximum and minimum range over the required bases only.
All perpendicular pairs are imposed. This is a conservative
explicit separation, with no attempt to optimize it.

The step away from equality allows **any number of bases
at a ray**. The mechanism is that three nearly equal fourth
moments at a ray give two nearly coincident bases. We
can count the cost of the second basis only on the small
set of angles where it differs from the first.

## 1. Folding around a shared ray

Suppose the width is strictly below ε², with ε = 10⁻⁶.
By continuity take p generic, parallel and perpendicular
to no ray. The minimum K₀ is below 1/2 by 101b §1.
Thus all K(B) are below 1/2 + ε² and every squared height
x is at most 0.667, by x²+(1−x)²/2 ≤ K(B).

Take a ray of height x in any number of bases. Orient it
towards p. In the perpendicular plane use the normalized
projection of p as first coordinate and either orientation
of the second coordinate. The two other rays of any of
these bases, oriented towards p, are

    (cos θ, σ sin θ),    (sin θ, −σ cos θ),

with 0 < θ ≤ π/4 and σ in {+1,−1}. The larger height
comes first. Break ties once per basis at this ray. Then

    K(B) = x² + (1−x)²(1 − sin²(2θ)/2).

For two such bases the difference of the squared sines
is at least sin²(2|θ−θ′|), by the sine difference formula
on [0,π/2]. Hence

    |θ−θ′| ≤ asin(√2 ε/(1−x))/2 < 2.2ε.

For instance asin(t) ≤ 1.001t for 0 ≤ t ≤ 10⁻⁵ by
the derivative bound. When the signs agree, the two ordered
pairs match up to this angular error. With different signs,
first reflect one basis in the plane of p and the shared ray.

In either comparison the two matched azimuths differ by
less than 4ε, and the two matched t values differ by less
than 7ε, where t is the tangent of latitude from 101b.
Indeed along the rotation in θ the heights remain between
their endpoint values. Azimuthal speed is at most 1/√0.333
times spherical speed, and the derivative of t with respect
to latitude is at most 1/0.333. The reflection preserves
the smaller distances to the shared slot.


## 2. A small motion of the cutoffs

Use the rules of 101b for K₀ with the interval boundaries
specified in §4 below. For each rule of positive cutoff q
choose a lower threshold in [q,q+0.0003] and an upper
threshold in [1/q,1/q+0.0003]. Choose them so that no
two t values at distance at most 7ε are separated by a
threshold. This is possible even for all 31 rays together.
In sorted order the gaps of length at most 7ε, including
their endpoints, have total length at most 210ε.

Use no arc below the lower threshold, the full circle
above the upper threshold and the tabulated f between them,
extending constantly past the right grid endpoint. For q = 0
use the original rule. All t values are below 1.42.
Independence is preserved since a ray above 1/q has no
active neighbour for this rule. As before ignore the finitely
many endpoints of arcs and marks.

For matched rays in §1 the active status agrees, as does
the decision to take a full circle above the upper threshold.
For a rule of maximum tabulated slope A put

    e = (4 + 7A) ε.

Then corresponding arc endpoints after the comparison move
by at most e. The g numbers at a shared slot, as defined in
101b §2, differ by at most e. Indeed active counts agree,
each relevant angular distance to the shared slot changes
by less than 4ε, its own width is fixed and its neighbour's
half-width changes by at most 7Aε.

## 3. Counting misses

The original number T of bases is at most 31. Indeed two
distinct rays have at most one common perpendicular, so
Σ binom(d,2) ≤ binom(N,2) for the degrees in the ray graph.
The average degree is at most six and each required basis
uses three edges used by no other basis.

Whenever a ray belongs to at least three remaining bases,
two have the same sign σ at it. Remove one of those two
bases, retaining the rays and all pair constraints. Repeat
until every ray occurs at most twice. Use **this** final
list to define the shared slots sᵢ in H(B) of 101b.

Consider a removed basis missed at an angle where the
same-sign basis retained at this step was hit. The shared
ray has identical arc, so a mate in the retained basis
was selected. It differs from its partner in the removed
basis at angles of total length at most 2e on this side
of the comparison. Indeed the arc endpoints move by at
most e, with no reflection in the same-sign case. Summing
over both mates costs at most 4e. Thus the original missed
angle union has length at most that of the final union
plus 4e per removal.

For the final list apply the overlap proof of 101b §2,
counting an edge at a shared slot only in the common marks.
This uses the **smaller** of the two values g,g′. The
number of active slots and hence γ agree in both bases.
The charge γ min(g,g′) in half-length units falls short of
γ(g+g′)/2 by at most e/2. All graph arguments in 101b
still apply. Alternatively this is the two-occurrence
case of [101c](101c-overlap-at-any-multiplicity.md).

By uncolourability the original union is the full circle
up to endpoints. Each removal costs at most 2e in
half-length units. Each remaining basis accounts for at
most three half shares of the e/2 losses on shared rays.
Hence for this rule

    π ≤ Σ_{B remaining} H(B) + 2Te ≤ Σ_{B remaining} H(B) + 62e.

Take the weighted average over rules, denoted by E. The
certificate below gives E A ≤ 34 and

    31.17 E H(B) < π(3 − Σᵢ sᵢ/2).

The right factors sum to at most 31 as before. Thus

    π < (31/31.17) π + 62(4+7·34)·10⁻⁶ < π,

a contradiction.


## 4. Checking the error allowance

Run the [same checker](check_circle.py) and the original
[circle rules](circle_rules.json) with

    python3 check_circle.py spread

It checks the slopes by rational differences and verifies
12 intervals and 130,956 boxes. For this bound change the
boundary between the tenth and eleventh rule lists from
0.4925 to 0.4929. For each interval of K₀ test the whole
interval of individual basis values K(B), extending the
upper end by 10⁻⁹. This includes the required extension
of ε². Enclose the middle height in [1/7,0.51] and
the largest by 0.667. These follow from the two
inequalities of 101b §4 and x²+(1−x)²/2 ≤ K(B).

The possible suffixes of active slots now allow a lower
threshold up to 0.0003 above q if q is positive. Only count
a full circle as guaranteed if the lower bound on the largest
t exceeds the original upper grid endpoint by more than
0.0003. If both choices might occur take the worse bound.
Linear interpolation is clamped at the grid endpoints.
This accounts for both threshold shifts in §2 and preserves
the original proof of pairwise compatibility.
