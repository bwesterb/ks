# Forcing one already needs seven independent frame cubics

Let ℬ be any list of real orthogonal triples in dimension three.
Require exactly one selection on each listed triple and at most
one per perpendicular pair. As in
[067i](067i-seven-listed-bases.md), write

    P_B(x) = (a·x)(b·x)(c·x),         B = {a,b,c}.

Unit representatives may be oriented arbitrarily. A selection
is coherent if its rays admit simultaneous signs making all
their mutual products positive.

**Theorem, by hand.** If the polynomials of ℬ span a space of
dimension at most six, then for **every** prescribed ray v
there is a coherent selection meeting every listed triple
and omitting v. In particular forcing a one, even in a colourable
family, needs seven linearly independent listed frame cubics.

More strongly there are **three coherent selections with empty
common intersection**. They need not be distinct. Thus given
any nonnegative weights on finitely many rays, one such
selection omits at least one third of the total weight. This
follows by averaging the omitted weights.

As a consequence, in an uncolourable family fix any ray x.
Count the perpendicular neighbours of x that occur in a listed
basis **missing x**. If there is at most one such neighbour,
the listed bases missing x alone already span all seven
dimensions. Indeed a smaller rank would give a colouring
omitting the neighbour, when present. Extend it by selecting x and
erasing all other neighbours of x, a contradiction. The extension
only needs to be independent. In particular deleting a basis of private
rays containing a ray of perpendicular degree three preserves
full rank.

## 1. Choice of a selection

Take any nonzero harmonic cubic C orthogonal to the listed
polynomials, as in 067i. We will give three coherent selections
with empty common intersection. Each hits all frames on which
C has zero pairing. We use the classification of
[067g](067g-the-three-leaf-star.md).

* In the Petersen case use [067f](067f-colouring-the-cubic.md).
  Any of the four points may serve as the distinguished point.
  A selected function must have its **strict** maximum or
  minimum there, since in the normalized chart all other
  coordinates are less than one. Thus at most two of the
  four choices can select any one v. Take any three choices.
* For the three-leaf star apply the same reasoning to the
  three function coordinates in
  [067h](067h-colouring-the-star.md). There are three choices
  and at most two can select v. A ray with all function
  coordinates zero belongs to none of the charts.
* In the zonal case use the pole as the third coordinate axis.
  Select all rays having a representative with first coordinate
  positive and the other two nonnegative. Every zero frame has
  a horizontal member h, meaning one with third coordinate
  zero. If h is unselected, the horizontal line k perpendicular
  to h is selected. The other two rays of the frame are an
  orthogonal pair in the plane of k and the pole. One has a
  representative with positive k coefficient and nonnegative
  pole coefficient, so is selected. All selections have positive
  mutual products. Use this rule in two coordinate systems that
  differ by a quarter turn around the pole. Their selections
  are disjoint by the projected horizontal quadrants, so the
  first one may be used twice.

The remaining case is a triangle of special rays with nonzonal
C. We give additional selections for this case in §§2–5.

## 2. A diagonal cubic with two or three positive coefficients

By 067g §2 choose axes and signs so that the zero-frame
equation is

    Σ cᵢ xᵢ yᵢ zᵢ = 0,

where the first m coefficients are positive and the rest
zero, with m = 2 or 3. Indices start at 1. Put pᵢ proportional
to 1/cᵢ² for i ≤ m with sum one and use E for their mean.
Use the isometric coordinates

    (f,t),      fᵢ = xᵢ/√pᵢ,         t = remaining coordinates,
    ⟨(f,t),(g,u)⟩ = E(fg) + t·u.

Thus t is a scalar for m = 2 and absent for m = 3. The
function coordinates f have **no mean restriction**. The cubic
equation on a frame (f,t),(g,u),(h,w) is just

    E(fgh) = 0.                                                  (1)

For each i ≤ m we will construct a coherent selection on
all these frames, using only rays in the chart

    fᵢ = 1,         fⱼ < 1  for every j ≠ i.                     (2)

Use these m selections, adding the nonnegative octant selection
of 067g §2 when m = 2. They have empty common intersection.
With m = 3 choose an index where the given ray has neither
a strict maximum nor a strict
minimum. With m = 2, if one coordinate vanishes choose that
index, and if both have the same strict sign choose an index
of smaller absolute value, breaking ties arbitrarily. If their
signs are opposite, the added octant selection
omits the ray.

## 3. Perpendicular partners

Use i = 1 in (2). Write M = max(0,f₂,…,fₘ) and work on the
part of the chart outside the closed simplex

    L = { M = 0, t = 0, E f ≥ 0 }.

Define d as the unique root in (M,1) of

    E[f²/(d−f)] + ‖t‖²/d = 0.                                    (3)

Indeed the left side is strictly decreasing. At the lower
end there is either a positive pole or the limiting value
−E f > 0. At the upper end there is a negative pole. The
nonzero derivative shows d varies smoothly, including at ties
among coordinates other than the first.

Put

    (g,u) = T(f,t),       g = −(1−d) f/(d−f),    u = −(1−d)t/d.

We have g₁ = 1 and gⱼ < 1−d for every j ≠ 1. The two
rays are perpendicular by (3), and

    fg = (1−d) f + d g,        (1−d)t + d u = 0.                    (4)

Thus the third ray completes a zero frame. Indeed its scalar
product with the combination on the right of (4) is exactly
the left side of (1). The inverse formula uses the parameter
1−d, which lies strictly in the required interval at (g,u)
and solves its equation (3) by perpendicularity. Therefore
(g,u) is also outside L and T is a smooth involution.

## 4. A logarithmic potential

Use the function

    Φ(f,t) = E[log|1−f/d| + f/d] − ‖t‖²/(2d²).

The derivative in d vanishes by (3). For any variation (η,τ)
in the chart we obtain

    DΦ[(η,τ)] = ⟨(g,u),(η,τ)⟩/[d(1−d)].                           (5)

Moreover Φ(T(f,t)) = −Φ(f,t). The two logarithms cancel
pointwise by

    1−g/(1−d) = 1/(1−f/d),

and the sum of the remaining terms is −1/d times (3).

Let o have f₁ = 1 and all other coordinates zero. It belongs
to L and its scalar product with every point of the chart
is p₁. On each half-line from o, parametrized by radius r,
the domain is an open interval and (5) gives

    dΦ/dr = −p₁/[r d(1−d)] ≤ −4p₁/r.

Thus Φ tends to plus infinity if the inner endpoint is r = 0,
and to minus infinity if the outer endpoint is infinite.

At a finite outer endpoint M and d tend to one. The first
logarithm tends to minus infinity, and all other terms are
bounded above. At a positive inner endpoint the half-line
runs along t = 0, fⱼ ≤ 0 for j > 1, and E f tends to zero
from below. Here d tends to zero. At the endpoint itself,
the limiting sum in (3) at d = 0, omitting zero terms, is
zero. At every fixed small positive d it is strictly negative.
This gives the claim by monotonicity. By (3) we have

    E f/d = E[f/(d−f)],

which stays bounded since fⱼ ≤ 0 for j > 1. The first
logarithm tends to plus infinity and every other logarithm
is nonnegative.

It follows that Γ = {Φ = 0} is a smooth closed radial graph
about o, since each half-line has a unique crossing with
nonzero radial derivative. Its closed region K contains L
in its interior and lies inside the chart (2). The map T
permutes Γ and interchanges the two sides where defined.

The mutual products in K are nonnegative, with equality only
at paired boundary points. To recall the argument of 067f §4,
the tangent at a point a of Γ is perpendicular to T(a) by
(5). For b fixed on Γ the function ⟨a,b⟩ has just two
stationary points on Γ. They occur when T(a)−o is parallel
to b−o, since the chart plane is perpendicular to o. The
value at a = T(b) is zero. At the other point T(a)−o is a
negative multiple of b−o, giving ⟨a,b⟩ > 0 since
⟨a−o,T(a)−o⟩ = −p₁. Take radial segments from o to get
the claim on all of K.

Select the interior of K and one ray from each boundary
pair, for example the lexicographically first. These
representatives have strictly positive mutual products.

## 5. All zero frames are hit

First take a zero frame with one ray (f,t) such that its
function values are nonzero and distinct, E f ≠ 0, and
t ≠ 0 if m = 2. Make a list of three numbers from the
function values, adjoining the number 0 when m = 2.

For either of the other rays (g,u) the vector (fg,0) is
perpendicular to the third ray by (1). Thus

    fg = a f + b g,        a t + b u = 0.

Neither coefficient vanishes. If a = 0 and b ≠ 0,
then u = 0 and g is supported at a single point, impossible
by orthogonality. If b = 0 then g is constant. At m = 3
this contradicts E f ≠ 0 and orthogonality. At m = 2 it
forces a = 0 and then u = 0 by orthogonality. Hence

    g = a f/(f−b),         u = −a t/b.

No denominator vanishes. Perpendicularity gives

    E[f²/(b−f)] + ‖t‖²/b = 0.

There is one root in each internal gap of the three ordered
numbers by strict decrease and the positive pole weights.
For m = 3 omit the scalar term entirely. The root zero is
excluded by E f ≠ 0. The two other rays give distinct
roots since the above formula fixes the ray at each root.

The map s ↦ s/(s−b) sends the three numbers to those for
the next ray, up to scale. This includes the appended zero
when m = 2. Its extremes occur at the endpoints of the gap
containing b. Indeed on either side of b it is strictly
monotone in the same sense and its two ranges lie on opposite
sides of one. Thus in cyclic order the three rays use the
three gaps, counting the outside gap for the original ray.

Exactly two of the rays have label 1 at an extreme. After
normalizing both at that label they lie in (2). Denote them
again by (f,t),(g,u). Evaluating the expansion at label 1
gives (4) for some d ≠ 0,1. Since

    1−gⱼ = d(1−fⱼ)/(d−fⱼ) > 0             for j > 1,

all denominators d−fⱼ for j > 1 have the sign of d. The
root equation (3) therefore forces 0 < d < 1, since otherwise
every nonzero summand would have the same sign. Now d > M
and the two rays are partners. One lies inside or both are on
the paired boundary. Thus the frame has a selection.

Finally the coordinate frame contains o, so is hit. In every
other zero frame at least one ray is nonspecial, since the
coordinate triangle is the only special triangle in
[067d §3](067d-ten-special-rays.md). Approximate that ray by
ones satisfying the generic conditions above. Their unordered
zero completions converge to the given one by uniqueness and
compactness, as in 067f §5. If the limiting frame has no
interior ray, pass to a subsequence with a fixed slot of the
eligible pair represented in K. Its limit lies on Γ by
compactness of K. The other slot converges to the partner
by continuity of T near Γ, taking a further subsequence
to fix the slot. This hits the limiting frame too, completing
the proof.
