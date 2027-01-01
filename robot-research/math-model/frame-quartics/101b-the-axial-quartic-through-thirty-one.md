# The axial quartic through 31 rays

**Theorem, computer-assisted.** On at most 31 distinct real
rays in dimension three require one selection per listed
orthogonal triple and at most one per perpendicular pair.
If uncolourable, then for **every** unit vector p the sum

    K(B) = Σ_{x in B} (p·x)⁴

takes at least two different values on the required bases B.
Use unit representatives. Bases need not be connected by
shared rays. All perpendicularities between different
components are allowed.

This settles the **axial case** of the
[quartic question](../handoff/076-forty-pointed-problems.md#g-quartics-after-the-cubic-theorem).
It excludes every annihilator (p·x)⁴ − (K/3)|x|⁴.
The full rank-ten conjecture, allowing general quartics,
remains open.

The proof is by averaging over **one angle**. It uses no
catalogue of graphs, numerical coordinates or previous
search bound. The computer checks a small collection of
piecewise linear functions by rational inequalities. A
shorter [hand proof](101-one-height-multiset.md) works through
78 rays if the bases are connected under sharing a ray.

## 1. Heights from one direction

Suppose K(B) is constant. Discard every ray outside the
required bases and let N count the remaining rays. Call
x = (p·u)² the height of u. On each basis the three heights
have sum 1 and sum of squares K, so K ≥ 1/3.

For K ≥ 1/2 select all rays of height greater than 1/2,
and at height 1/2 select one member of each perpendicular
pair. There is only one possible mate at this height, by
projecting p onto the pair. Every basis is hit since three
heights bounded by 1/2 have sum of squares at most 1/2,
with equality only for 0,1/2,1/2.

Hence assume 1/3 ≤ K < 1/2. Every height is positive,
since a zero would leave the other two with sum of squares
at least 1/2. Every height is below 2/3 by
x² + (1−x)²/2 ≤ K. Orient the rays towards p and take
their horizontal azimuths. Write

    t(x) = √(x/(1−x)),       D(s) = π/2 + asin(s).

Perpendicular rays at heights x,y have t(x)t(y) ≤ 1 and
smaller azimuthal distance D(t(x)t(y)). Within a basis the
three smaller distances are its **successive gaps**, as
each lies strictly between π/2 and π.

Any given height fixes both remaining heights up to order,
as in [101](101-one-height-multiset.md). In particular
**a ray is in at most two required bases**. One prescribed
mate height gives at most two possible azimuths and each
perpendicular pair determines its completion. Call a ray
shared if in two bases.

## 2. Selecting from the circle

A rule chooses a cutoff q ≥ 0. Call rays active if t ≥ q.
Each active ray has an azimuthal arc of half-width f(t)
between 0 and π, centred at its azimuth. Use open arcs and
ignore the finitely many endpoints. For a common angle
select all rays whose arcs contain it. Impose

    f(t)+f(u) ≤ D(tu)     for q ≤ t,u ≤ √2 and tu ≤ 1.                (1)

This ensures independence on **every** perpendicular pair.
If q > 0 we set f(t) = π for t > 1/q, since every
perpendicular ray is inactive. Inactive slots have f = 0
and supply no arc.

Take a basis B and set L(B) = π − Σ f(t). Its missed angles
have length 2L(B) since its arcs are disjoint. We will
subtract overlaps at shared slots. Use the following numbers
gᵢ for the three slots of B.

* With at least two active slots, at an active i take

      gᵢ = min_{j active, j ≠ i} [D(tᵢ tⱼ) − f(tᵢ) − f(tⱼ)].

* With just one active i take gᵢ = π − f(tᵢ).
* At any inactive slot take gᵢ = 0.

Write sᵢ = 1 for a shared slot and 0 otherwise. Put

    H(B) = L(B) − (γ/2) Σ sᵢ gᵢ,
    γ = 1 for just one active slot, 5/6 otherwise.

**Overlap bound.** For every such rule in an uncolourable
family,

    Σ_B H(B) ≥ π.                                               (2)


To prove this, in each of the two directions immediately
outside the arc of slot i, mark an interval of length gᵢ.
These are missed angles of B. With three active slots
this follows from the successive gaps. With two active
slots, the long way around has at least as much room as
the short way. Active arcs of width zero can be treated
as marked azimuth points for locating the gaps. With just
one active slot, the two intervals partition the complement
up to endpoints.

At a shared slot these marks are **identical** in its two
bases, including the designation of the two ends of the arc.
This uses the common multiset of heights at a shared ray.
For a fixed generic angle form a graph on the missed bases.
Put an edge for each shared slot whose marked intervals
contain that angle. It is a simple graph since two distinct
bases share at most one ray.

A basis with one active slot has degree at most one. Its
edge, if present, is an isolated edge since the other
endpoint also has just one active slot. Every other missed
basis has degree at most two, one for each end of its gap
containing the angle. If two marks apply, one comes from
the clockwise side of a slot and one from the anticlockwise
side of a different slot.

Thus all cycles are even by alternation of the sides around
the cycle. There is no four-cycle. Its four shared rays
would be distinct and successively perpendicular, giving
the two opposite rays two different common perpendiculars.
So all cycles have length at least six.

Charge one per vertex and subtract one per isolated edge
of the one-active type and 5/6 per other edge. Each path
component, including a single vertex, leaves at least one.
So does every cycle. There is at least one vertex for each
angle by uncolourability. Integrating over the circle and
dividing by two gives (2). The factor 1/2 on the credit in
H splits an edge between its two ends.

## 3. Averaging rules and counting rays

Use a finite list of valid rules j, with positive weights wⱼ.
Write Hⱼ for the preceding expression evaluated using rule j.
We check for every possible sorted triple of heights and all
eight patterns of shared slots that

    31 Σⱼ wⱼ Hⱼ(B) < π (Σⱼ wⱼ) (3 − Σᵢ sᵢ/2).                  (3)

The rightmost factor sums to **N** over the bases, since
a shared ray contributes one half in each of two bases.
By (2) the left side sums to at least 31π Σ wⱼ. Hence
N > 31.

The rule list is chosen once for the common K. In fact the
argument also works if K is constant only **within** each
component under sharing a ray, provided all the values lie
in one of the checked intervals and are below 1/2.
No bound on the number of components is used.


## 4. Checking the certificate

Run from this directory, with standard Python 3 and assertions
enabled,

    python3 check_circle.py

[check_circle.py](check_circle.py) checks (1) and (3) for
the explicit [rule lists](circle_rules.json) using integer
arithmetic and rational bounds for π. Output ends with

    verified 12 intervals and 83942 boxes

Here are the interval endpoints in units of 1/10000. Both
ends are included in the inequalities. The proof uses
1/3 ≤ K < 1/2.

    3330 4400 4700 4800 4825 4840 4855 4870 4885 4900 4925 4950 5000

Each JSON record has the two endpoints and the list of rules.
A rule gives 100q, its positive integer weight and the values
of f in units of 10⁻⁸ radians on a uniform grid including
both endpoints of

    [q, min(1.42, 1/q)],

taking 1.42 for the upper endpoint at q = 0. Interpolate
linearly. The number 1.42 is above √2, the largest t needed.
The functions are nondecreasing. To find the rules, sample
height triples, put variables on the weighted grid values
wⱼ fⱼ, impose the tangent bounds below and use auxiliary
variables below each candidate for wⱼ gᵢ. Minimizing the
worst ratio in (3) is then a linear program with Σ wⱼ fixed.
The proof uses only the displayed certificate, with no
optimality or accuracy requirement on that search.

### Pair test

For each rectangle of grid intervals with smallest product
at most 1, use one tangent line below the convex function
D(s), 0 ≤ s ≤ 1. For example take its point of tangency
near the product of the interval midpoints, moving left
when necessary to stay below 1. The checker uses the value
k/S in the function check_grid, with S = 10¹². It requires

    f(t)+f(u) ≤ D(k/S) + (tu−k/S) / √(1−(k/S)²)

at all four corners, including any corners with tu > 1.
The difference of the two sides is affine separately in
each coordinate, so this suffices on the entire rectangle.
For the square root in the slope the direction of rounding
depends on the sign of the increment.

The function arc bounds D from below by writing it as
π − 2 asin(√((1−s)/2)). For z² ≤ 1/2 the power series
of asin(z)/z has coefficients binom(2j,j)/(4ʲ(2j+1)) on
z²ʲ, all at most one. After forty terms its tail is below
2/S. The checker uses upper bounds for the coefficients and
rounds each operation upwards. The bounds on π use Machin's
identity and the alternating series for atan.

### Basis test

Write the ordered heights as x ≤ y ≤ z. Then

    (z−x)² = 2K−1+2y−3y²,          z−x ≥ |1−3y|.

These inequalities and K ≤ 1/2 give 1/6 ≤ y ≤ 1/2.
Subdivide the rectangle in y and K, bisecting the longer
side whenever the upper bound in (3) is inconclusive.
The function cell bounds the right side of the identity
by the endpoint values of the quadratic in y and its vertex
if applicable. Discard boxes violating the second inequality.
Otherwise use x+z = 1−y to enclose x,z and hence all three
t values by directed integer square roots.

For each rule, test every suffix of active slots possible
in this box. Bound L above using the lower endpoints for f
and bound g below using the upper endpoints for f and
the lower endpoints for D. For a slot active only on part
of the range, clamp to the rule's grid endpoints. The
possibility t > 1/q gives cost zero since the basis is then
always hit and the overlap credit is zero. In the code,
the four entries of a choice are an upper bound on 12L
and lower bounds on the three credits 6γgᵢ, all scaled
by S. The maximum over possible choices is taken separately
for each pattern of shared slots. This verifies the strict
inequality over the whole rectangle by subdivision.

The checker never needs to know which rays are perpendicular
outside the required bases. Inequality (1) already includes
every such pair.
