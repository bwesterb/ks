# Forcing a zero with independent touched pairs

Use the notation of [006](../forcing/006-one-untouched.md). A touched
base leaves a pair of options after setting v to 1. Assume **no option
of one touched pair is perpendicular to an option of another touched
pair**. All orthogonalities involving untouched bases are allowed.
Write c(r) for squared cosine to v. These partial results hold for
arbitrarily many touched pairs.

* With two untouched bases forcing is impossible. Thus a forcing
  family with exactly two needs a conflict between touched pairs.
* With three untouched bases forcing requires some ray in those
  bases with c > 0.45.
* With four untouched bases forcing is impossible if one of them
  has a ray with c ≥ 0.883 and all three others have c ≤ 0.45
  throughout. Two bases with such high rays suffice regardless of
  the remaining two.
* The more flexible test below applies to all numbers of bases.
  These criteria leave the general ten-base conjecture open.

## A pairwise compatibility condition

Take coordinates (r,1) from 006. Let R = |r|, so c(r) = 1/(1+R²).
For a selection of roots from the untouched bases it suffices to have

    |r||s| − r·s < 2

for every pair selected. Indeed this excludes a direct conflict
r·s = −1 by Cauchy-Schwarz. If one touched pair cannot be filled,
two selected rays block opposite options. On the line of the planar
options their projected signed coordinates then multiply to −1.
But the minimum of (r·e)(s·e) over planar unit e is
(r·s − |r||s|)/2 by the cosine product formula. Thus each touched
pair has an available option. Select one in each, independently.

## Arcs

Set L = 47/40, K = 1.18577, and

    B(c) = K + (L/2) log(c/(1−c)) = K − L log R.

Give r an open arc centred on its planar direction of half-width
B(c), with nonpositive values empty and widths above π capped at π.
At a common point of two arcs their rays satisfy the compatibility
condition. For RS < 1 this is automatic. Otherwise their separation
is strictly less than

    2K − L log(RS) ≤ 2 asin(1/√(RS)).

Indeed asin(exp(−t)) is convex for t ≥ 0, and its tangent of slope
−L at t = log(1+1/L²)/2 has intercept
atan(L) + (L/2) log(1+1/L²) > K. This proves the claim using the
half-angle formula. In particular arcs within one base are disjoint.

Let W be the sum of clipped half-widths in a base. If the untouched
bases have Σ (π−W) < π, a common direction exists by arc lengths.
One may also remove from this sum any base containing c ≥ .883
by selecting that ray separately. Every nonempty arc has c > .117,
so these additional rays are compatible by RS < 1. Such a removal
does not impose further restrictions on the touched pairs.

## Uniform estimates

Let z be the zero of B. The [rational checks](check.py) show
.117 < z < .11730. We claim W > π/2 for every base and W > 2π/3
if its three c values are bounded by .45.

To minimise W, move mass from larger positive-width coordinates to
any coordinate below z until all are at least z. This cannot increase
W. Above z, the largest possible coordinate is 1−2z < .766, so the
upper clip at π does not intervene. For x ≥ y ≥ z with x+y ≤ 1,
B'(x) ≤ B'(y) since x(1−x) ≥ y(1−y). Thus pushing mass from the
smaller to the larger until one reaches a bound cannot increase W.
The unrestricted minimum occurs at (1−2z,z,z), and the .45-bounded
one at (.45,.55−z,z). The strict numerical estimates follow from
monotonicity and the upper bound .11730 for z. This proves the
claims via the common direction test.

## Allowing interactions

For longer chains use the same planar arcs with a modified tangent.
If selected roots cause a conflict after closing under projections,
take two paths to the conflicting endpoints. If they share a vertex,
use the last common ancestor in a projection tree as in 006, tracing
both paths from a single root. Otherwise the branches start at two
roots and are disjoint. With m projections altogether and initial
separation δ, the triangle inequality and log-cosine concavity give

    1 ≤ RS cos((π−δ)/(m+1))^(m+1)

when the cosine argument is < π/2. Larger arguments exclude such a
conflict outright. For a common ancestor use R = S from the original
root and δ = 0. Hence for a uniform bound m ≤ k one can replace the
arc half-width by

    π/2 − (k+1)/2 · acos(exp(−t₀)) + (k+1)Lt₀/2 − L log R,
    t₀ = log(1+1/L²)/2.

This is the tangent of half the minimum allowed separation for a
conflict as a function of log R, evaluated for equal radii. Equivalently
apply convexity to π − (k+1) acos(exp(−t)) at t₀, with
t = log(RS)/(k+1). The bound k may be taken as the largest connected
component size on touched pairs joined by option conflicts, since
each nonempty branch lies in that component. Arcs for k > 1 may be
too short to prove a uniform result. The k = 1 formula recovers
the preceding tangent up to the rounding in K.

No local general proof was found in the cited rounds or the local
literature survey. External verification was blocked by an expired
web access token. No priority claim is made.
