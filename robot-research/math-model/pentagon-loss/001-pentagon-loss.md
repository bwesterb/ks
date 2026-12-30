# The exact polygon loss on a pentagon

**Result.** In a real three-dimensional KS system with 11 bases, suppose each
ray of each base has at most two neighbours that count for it, in the sense of
[round 35](../../notebook/35-taking-over.md). Then there is no pentagon of
extra right angles among rays belonging to bases. This proves and slightly
extends the numerical observation in [round 37, §4](../../notebook/37-squeezing.md).
There can also be at most one incidence with fewer than two counting neighbours.

The sharp loss on the five incidences is 0.02699669829… vs 0.02645752727…
available. This is a local extremum, with the five pairs of base mates
free to rotate separately. No claim that an actual KS system attains it.
No change to the overall ray bound. Hand proof with a few constants enclosed
by [check.py](check.py), standard Python 3, not formalised in Lean.

## From the graph to five angles

An extra edge belongs to no base. A neighbour of v outside its base B
counts if it belongs to a base missing v. In particular both neighbours
on an extra pentagon count for every choice of B through v.

For each incidence (B,v), put the two base mates and all counting neighbours
on the projective circle in the plane perpendicular to v. Let t run over
successive gaps, summing to π. Set

    f(t) = (2/π) asin(sin(t/2)/√2),     a = π/4.
    Q(B,v) = 1 − Σ f(t).

Q is the probability that v is closer to a random direction than all
these rays. Indeed in spherical polar coordinates around v on a hemisphere,
at azimuth u from the nearest line the boundary has cotangent of polar
angle cos u. Integrating cos u / √(1+cos²u) on each half-gap gives f.

The take-over rule gives Σ Q ≤ 2T for T bases. Process rays in decreasing
absolute projection, selecting a ray unless blocked by a previously selected
neighbour. A neighbour whose every base contains the new ray can be evicted
at that step. Covered bases stay covered. Some base must end uncovered,
so none of its rays could have won its comparison. For each base the three
wins are disjoint. Thus 1 ≤ Σ_B (1 − Σ_v Q).

With at most two counting neighbours, Q ≥ q = 1 − 4f(a) by concavity
(pad by zero gaps). One or fewer costs at least 2f(a) − f(2a) > 0.015552
above q, since one of the two quarters between mates stays whole. Thus

    Σ (Q − q) ≤ T(1 − 3q) − 1 < 0.026457528     for T = 11.

## The exact one-incidence problem

Let x be the squared cosine between two counting neighbours and put
d = asin √x, so their acute angle is π/2 − d. With exactly those two
neighbours, the minimum of Q − q over the position of the mates is
min(A(x), B(x)), where

    A = 4f(a) − 2f(a+d/2) − 2f(a−d/2),
    B = 4f(a) − f(2a) − f(2a−d) − 2f(d/2).

For different quarters the two positions measured from the preceding
mate differ by d in absolute value. Concavity and reflection about the
quarter midpoint give the symmetric optimum. For one quarter the middle
gap is fixed and the two outside gaps optimally split d equally.

Here are two useful affine bounds. Write x* = (3−√5)/2.

    min(A,B) ≥ 0.015 x − 0.000430                      (0 ≤ x ≤ 1)
    min(A,B) ≥ A(x*) + A'(x*)(x−x*)                  (0 ≤ x ≤ 3/4).

Proof details for reproducing the constants:

* A is increasing and convex in x. Indeed g = −f'' is proportional to
  sin(t/2) / (1+cos²(t/2))^(3/2), convex on [0,π/2]. The sign of its
  second derivative in the interior is that of 7−7u−2u² with
  u = sin²(t/2) ≤ 1/2. Now dA/dd is the integral of g from a−d/2
  to a+d/2. Dividing by d gives a nondecreasing average by convexity.
  Multiply by the increasing d/sin(2d) to get A'(x).
* B is convex in d, with minimum at d = π/3, hence B ≥ 0.012928.
  For x ≥ 3/4 it is also convex in x since d(x) is convex there and
  B is increasing there. For x ≤ 3/4 both lines are below 0.011587
  (check the right endpoint).
* For the first line take tangents in x to A at d = 0.54545 and to B
  at d = 1.36088, in radians. Each slope differs from 0.015 by less
  than 0.0000001 and each function minus 0.015 x at tangency exceeds
  −0.000429. This suffices over an interval of length one. The second
  line follows directly from convexity of A.

## The pentagon couples the five losses

Number the rays modulo 5 and let xᵢ be the squared cosine between rays
i−1 and i+1. The four-in-a-row identity from
[round 38](../../notebook/38-all-angles-at-once.md) gives
xᵢ = (1−xᵢ₋₂)(1−xᵢ₊₂). Write S = Σ xᵢ. Then

    2 − S = x₀ (1 − x₁ − x₄) = ∏ (1 − xᵢ).

Here subscript 0 in the identity indexes a vertex. To see the product,
subtract x₁x₄ from (1−x₁)(1−x₄) and use the recurrences for x₁,x₄.
There is a stronger bound conditional on any one diagonal x, say at
vertex 0. Set u = 1−x₂, v = 1−x₃. Then uv = x,
x₁ = v(1−x₄), x₄ = u(1−x₁). Solving gives

    2 − S = x(1−u)(1−v)/(1−x) ≤ H(x) = x(1−√x)/(1+√x).

Distinct rays give x < 1. Equality is possible at u = v.
H peaks at the regular value x* = (3−√5)/2, by differentiation.
In particular S ≥ 2−H(x*) = 5x*.

If every diagonal is ≤ 3/4, sum the second affine bound
to get at least 5A(x*) = 0.02699669829… . Equality occurs locally for
the regular ring with symmetric mates. For example take five unit vectors
with common squared height 1/√5 and azimuth step 144 degrees. Consecutive
vectors are orthogonal and all diagonals have squared cosine x*.

If any diagonal exceeds 3/4, H is decreasing there, so the first affine
bound gives at least

    0.015 (2 − H(3/4)) − 5 · 0.000430 > 0.027042.

Either exceeds the available slack. This proves the result.

## Use beyond that degree pattern

For arbitrary degrees one can subtract 5A(x*) from the sum of the ordinary
polygon failure bounds for each pentagon using five incidences with exactly
two counting neighbours, provided no incidence is charged twice. This
works even if some of the edges are in bases, provided both cycle
neighbours count at each chosen incidence. Fractional packing works too.

The conditional bound 2−S ≤ H(x) may be more useful for the linear test
of [round 39](../../notebook/39-rings-of-five.md). H is concave in x
(H'' = −(3+√x)/(2√x(1+√x)³)). Every tangent is a valid linear cut
S ≥ 2 − H(r) − H'(r)(x−r), rational for rational √r. At r = 1 this
reads 4S ≥ 7+x, and the limiting tangent at zero gives S ≥ 2−x.
These cuts retain information when the usual lower bound on S is slack.
