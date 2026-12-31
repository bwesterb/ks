# Thirty-five contacts in every real KS family

**Theorem, computer-assisted.** For any finite family of distinct
real rays in dimension three, require exactly one 1 in each of a
list of distinct bases and at most one 1 per perpendicular pair.
If the family is uncolourable, the list contains at least
**35 unordered pairs of disjoint bases in contact**. There is no
restriction on multiplicities, cycles or number of rays.

A contact means there is a perpendicular pair across the two
bases. This pair is unique by the common normal argument. The
same perpendicular pair can supply several contacts.

The earlier [045](../threshold/045-two-averages.md) and
[045b](../threshold/045b-odd-cycles.md) obtain 35 in restricted
cases. Here a single random ranking suffices. It uses both the
pole and the spin of a reference frame.

## The ranking and why it suffices

Take a uniform random orthonormal frame. Let p be its pole and φ
the longitude of a unit representative of a ray x in that frame.
Use the score

    |p·x| + 0.081 cos(6φ).

A change of representative makes no difference. Ignore poles and
ties, sets of measure zero as in [063](063-sixfold-longitude.md).
This score uses the same harmonic suggested by the variation in
063, now with constant amplitude over the whole sphere. The proof
below is independent of the variation calculation.

Choose the highest-scoring member of each base. Some two disjoint
bases have perpendicular winners. Indeed, as in
[044](044-simultaneous-winners.md), process the winners from lowest
to highest, selecting each unless blocked by a previous selection.
If a base B ends unhit, its winner y was blocked by the winner x
of some base A. Thus x lies outside B and y lies outside A since
its score is higher. Any shared ray would be perpendicular to both
x and y, forcing y into A. This proves the assertion.

For a contact by rays x in A and y in B, let α be the angle of y
to the nearer of the two mates of x in A. Define β symmetrically
at y. Both angles lie in (0,π/4]. We will bound the probability
that x and y both win by

    4,032,782,986 / 137,438,953,472 < 0.029343 < 1/34.         (1)

The first result follows by summing these probabilities over
contacts. At least one clash is required for every strict order.

## 1. Three scalar parameters for the random frame

Use axes x,y,z with z = x × y. Reflect into the positive octant,
applying each reflection to the bases too. Write the pole there as

    p = (t,Y,Z) = (t,L cos s,L sin s),     L = √(1−t²).

Then t is uniform in [0,1] and s is independently uniform in
[0,π/2]. The conditional spin ψ = 6φₓ is uniform modulo 2π.
Either handedness gives the same scores.

Put q = π/2 for the period of the unordered pair of mates. Let
the first pair have one ray y cos a + z sin a, and the second
one ray x cos b + z sin b. In the folded coordinates a,b are
independently ±α,±β modulo q. Indeed their signs are multiplied
by the signs of YZ and XZ in the original octants.

Define

    v(t,r) = atan2(sin r, t cos r),        0 ≤ r ≤ q,
    ρ = a − s mod q,    σ = b − atan2(Z,t) mod q,
    ψ' = 6v(t,s) − ψ mod 2π.

For x to win we need the first of these three quantities to
dominate the other two, with ε = 81/1000.

    t + ε cos ψ
    L cos ρ + ε cos(ψ + 6v(t,ρ))
    L sin ρ + ε cos(ψ − 6v(t,q−ρ))                             (2)

Use exactly the same test for y, replacing (t,ψ,ρ) by (Y,ψ',σ)
and recomputing L.

To see (2), choose the first mate at angle s+ρ. Its equatorial
projection makes a signed angle with that of x whose cosine and
sine are proportional to (−t cos ρ,−sin ρ), by taking the dot
and the oriented cross product. The longitude difference is thus
v(t,ρ) modulo π. Take the other mate at s+ρ−q. At y the order of
the coordinates is reversed, so reverse all longitude signs.
The difference φᵧ−φₓ is −v(t,s) modulo π, from the pair (−tY,Z).
This explains ψ' and in particular the **shared** spin in (2).

## 2. Upper sums for all contact angles at once

Use the following numbers of equal bins.

| Parameter | Interval | Count |
|---|---|---:|
| t | [0,1] | D = 4096 |
| s | [0,q] | S = 4096 |
| ψ | one turn | N = 1024 |
| each of a,b | [0,q] | M = 4096 |
| relative mate angle ρ or σ | [0,q] | R = 16384 |

**Monotonicity.** A winning height t exceeds 7/16 since otherwise
t + 2ε < √((1−t²)/2). Thus in a clash t and Y are both in
[7/16,15/16]. For fixed ψ and ρ, either score advantage in (2)
is increasing in t on this interval. In fact

    |∂v/∂t| = sin r cos r / (t²cos²r + sin²r) ≤ 1/(2t),

so the derivative of the advantage is at least 1−3ε/t > 0.

**Precomputation.** At every height grid point in this range and
every spin grid point jδ, δ = 2π/N, store an outer cover of the
relative mate angles for which (2) can hold with spin within δ of
jδ. Bisect [0,q] recursively. On an interval [l,h] the first mate
has height in [L cos h,L cos l] and v in [v(t,l),v(t,h)].
Add the range of its spin term and compare with the possible
anchor scores. For the other mate use [q−h,q−l] and negate the
spin centre. Discard only intervals where a mate provably wins.
Keep intervals of guaranteed success and all remaining intervals
at resolution q/R. Merge adjacent kept intervals.

**Covering a cell.** In each (t,s) box round t up, and round the
largest possible Y up to the next height grid point. A box can be
skipped as soon as the upper bound for Y is below 7/16. Otherwise
use the two upper heights in the precomputed test.

Enclose F = 6v(t,s) by its endpoint bounds using that v decreases
with t and increases with s. Pick the integer K nearest the
midpoint of this enclosure in units δ. Check |F−Kδ| ≤ δ over
the box. For every fixed pole use N equal spin intervals centred at

    jδ + (F−Kδ)/2,        j = 0,…,N−1.

On the j-th interval ψ is within δ of jδ and ψ' is within δ of
(K−j)δ. This choice lets us include the correct joint spin event
with one table lookup at each end. Each interval has conditional
probability 1/N even though its centre depends on the pole.

Shift the first list of possible relative angles by the interval
for s and the second list by the interval for atan2(Z,t).
The latter increases with s and decreases with t. For every pair
of resulting intervals add one to all bins of a,b meeting the
rectangle in their interiors. This can only overcount. The code
uses four changes at rectangle corners, then two prefix sums.
Fold modulo q and add the four independent sign choices. Also
average the bounds obtained on interchanging the bases.

This counts in units of 1/(8DSN). It suffices to cover contact
angles in open bins. The probability is continuous by bounded
convergence since ties or poles in either fixed base have measure
zero. Thus all bounds with continuous right sides extend to bin
edges, including the symmetric case α = β = π/4.

## 3. Integer verification

Run [frame.cpp](frame.cpp) with [grid.hpp](grid.hpp) in this directory, allowing about
0.8 GB of memory.

    g++ -std=c++20 -O3 -march=native frame.cpp -o /tmp/ks-frame
    /tmp/ks-frame

Angles use T = 2²⁰ units to the quarter turn. Sines and lengths
use Q = 2²³ units to one. The range of a cosine on an interval
uses both endpoints and checks for an interior maximum or minimum.
The start estimate for an arctangent uses floating point. Each
endpoint is certified by an integer cross product with the sine
and cosine enclosures, or the trivial limit 0 or T. Square roots
are likewise checked by squaring. All score comparisons and
counts use integers.

For the sine table the fixed-point scale is H = 2⁵⁶. The input
angle differs from the intended grid angle by less than 10⁻¹⁵.
Here 3.141592653589793 < π < 3.141592653589794 follows for example
from 14 terms and the alternating remainder for each arctangent
in π = 16 atan(1/5) − 4 atan(1/239). On [0,π/2] form successive
absolute Taylor terms by multiplying twice by the argument, with
division by j and j+1 at the two stages, j = 2,4,…,26. Each step
contracts the preceding absolute error by a factor at most 0.42
and adds at most 2/H through truncation. Thus each term has error
below 4/H. The tail after degree 27 is bounded by 1.571²⁹/29!.
After truncating to Q units, two units on each side suffice.

The largest phase discrepancy is 3998 out of 4096 units per
spin bin. The maximum in (1) occurs in bin 1728 in both contact
parameters, starting at 37.96875°. This locates the largest
**upper sum**, which need not be the actual maximiser.

## 4. A price for contacts at smaller angles

The same run proves the simultaneous bound

    P(α,β) ≤ 0.02935 − 0.012 (d(α)² + d(β)²),
    d(θ) = max(0, cos²(2θ) − 0.15).

Indeed d decreases on the quarter of interest [0,π/4], so the
checker rounds it up at the left endpoint of each bin. With den
= 8DSN and v the count for the bin, u,w in the code are upper
bounds on 100Q times the two d's. The assertion is

    5 Q² (29350 den − 10⁶ v) ≥ 6 den (u²+w²).

In particular 35 contacts require the sum of d² over their
70 ends to be at most 109/48. This price is additive within the
frame experiment. One may also apply 044 independently to the
entire list, avoiding the use of different rankings for different
contacts within a single sum.
