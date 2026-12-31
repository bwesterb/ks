# How many islands must be close together?

Let T specified bases on at most 30 distinct real rays in
dimension three be uncolourable with all perpendicular pairs
imposed. Use the islands of [038](038-sharp-island-area.md),
with antipodes identified. Distance between two islands means
the infimum of projective angular distances between their points.
For d > 0 form the graph on islands joining pairs at distance
**strictly below d**.

**Examples of the bounds.** At twelve bases at least **eleven
pairs** are closer than 9.7356…°, the distance forced by two
blockers 60° apart in [038d](038d-separated-islands.md).
There is a connected group of at least five islands using steps
below 15°, and a group of at least fifteen using steps below 30°.
At fourteen bases at least six pairs are closer than 20.905…°,
and at fifteen at least three pairs are closer than 30°.

These are global conditions on groups of choices. For instance
in each of the eleven pairs above, **at every changed ray**
all its blockers in the opposite selection fit in an arc shorter
than 60°. The bounds hold for any lists whose integer b from
[039b](039b-more-bases.md) is at most 30, even if they have
more than 30 rays.

## 1. Counts

Put d₁ = asin(1/3)/2 and d₂ = asin(2/3)/2. These give
absolute-product thresholds 1/2 and 1/5 in 038d §3.
All table entries are **lower bounds**. The first column after
the distance counts islands simultaneously within d/2 of one
point. They give a clique. The cover column counts islands
needed to meet every close pair. The last column is the size
of a largest connected component.

| T | d | At one point | Pairs | Cover | Component |
|---:|---:|---:|---:|---:|---:|
|12|8°|2|4|2|2|
|12|d₁|2|11|4|2|
|12|12°|2|16|7|3|
|12|15°|2|19|11|5|
|12|d₂|3|23|15|9|
|12|30°|4|35|19|15|
|13|12°|2|4|2|2|
|13|15°|2|9|5|2|
|13|d₂|2|14|10|4|
|13|30°|3|21|14|8|
|14|d₂|2|6|4|2|
|14|30°|2|10|9|4|
|15|30°|2|3|3|2|

At T = 16 some pair has distance below 45°. For T = 12 and
b ≤ 29 the cover bounds in the six rows become 2,5,8,11,15,20.
The pair bounds become 5,11,16,20,24,35. Other multiplicity
bounds can be inserted directly using 039b.

## 2. Area after expansion

Use area divided by 2π on the projective plane. Write a for a
strict lower bound on total island area, and use the following
uniform upper bound on one island from 038.

    F = 0.020529465.

For r = d/2 take the open r-neighbourhood of each island.
Two such sets intersect exactly for a close pair. The area
of the r-neighbourhood of an island of area x is at least

    E(x,r) = 1 − (1−x) cos r + √(x(2−x)) sin r.

This is the area of a cap of radius acos(1−x)+r in our
normalization. Use the
[spherical isoperimetric inequality of Lévy](https://yufeizhao.com/pm/sp19/pmnotes.pdf#page=86)
on one of the two lifts. The two expanded lifts stay disjoint
here. Indeed each lift has diameter at most 60°. Inside the
gap of its missed basis an island lies in a fixed octant, since
a zero coordinate would force one of the others to be at least
c = 1/√2 in absolute value. Make the coordinates positive.
They sum to at least 1/c, since the sum of squares is one
and each coordinate is at most c. For two such points p,q,

    p·q ≥ Σᵢ (c(pᵢ+qᵢ)−c²) ≥ 1/2.

Here we used (c−pᵢ)(c−qᵢ) ≥ 0.

For 0 < x ≤ B ≤ 1 the function E(x,r) is increasing and
concave. If an empty set is charged zero, concavity still holds.
Thus among parts of total mass more than a, each of mass at
most B, a lower bound for the sum of the charges is

    L(a,B,r) = k E(B,r) + E(a−kB,r),       k = floor(a/B),      (1)

with the second term omitted at zero. This follows by moving
mass from the smaller of two partly filled parts to the larger
until one is empty or full.

Set L = L(a,F,r). The mean number N of expanded islands at a
point is strictly greater than L. This gives the first column
by integrality. Removing h islands leaves area greater than
a−hF. If this is positive and L(a−hF,F,r) ≥ 1, some two
remaining expanded islands overlap. Hence a vertex cover costs
at least h+1.

This argument also gives a version in terms of **actual areas**.
For any subfamily with more than a′ area and at most B per
island, use L(a′,B,r) instead. Smaller islands require more
overlap for the same total area.

## 3. The price of one overlapping pair

Take 0 < d ≤ 30°. Different island selections differ on a
perpendicular pair x,y, one selected on each island, by
maximality. Orient the first lift towards x. At most one of the
two lifts of the second island has its expansion intersecting
this first expanded lift. Otherwise two points in opposite
lifts of the second island are less than 4r+60° ≤ 120° apart,
contradicting the diameter bound.

Orient y towards that possible second lift. The intersection
is inside the lens where both products with x and y exceed
cos(π/4+r). In coordinates with x,y as first axes let t be
the third coordinate. Set s = sin(2r). For |t| < √s the
available longitude interval has width

    π/2 − 2 asin(cos(π/4+r)/√(1−t²))
      = asin((s−t²)/(1−t²)).

There is no interval outside this range. Use area element
dt times longitude, divide by 2π and use symmetry in t.
Bounding asin on [0,s] by its chord, the normalized overlap
is at most

    P(r) = (2r√s/π) ∫₀¹ (1−u²)/(1−s u²) du
         = (2r√s/π) Σⱼ≥₀ 2 sʲ / ((2j+1)(2j+3)).              (2)

The use of just **one** oriented lens matters for this bound.

For an integer j ≥ 0 we have binomial(N,2) ≥ jN−j(j+1)/2.
Integrate with j = floor(L). Each close pair contributes at
most P(r). Hence the number of close pairs is at least

    (j L − j(j+1)/2) / P(r).                                  (3)

## 4. Connected components and antipodes

Suppose no component contains more than k islands. Treat each
component as one set of area at most kF. Their open expansions
are disjoint. We claim the same bound E(x,r) holds for each
component of area x whenever **E(kF,r) ≤ 1/2**. Thus

    L(a,kF,r) ≥ 1

excludes this k, giving the last column. A component might
connect the two antipodal lifts, so an extra argument is needed.

Here is a proof for any finite union of islands. On the sphere
lift the entire union and denote its open t-neighbourhood by
Vₜ, with area A(t) normalized by 4π. The initial area is x.
It suffices to consider A(r) < 1/2.

If Vₜ has no connected component containing antipodes, choose
one component from each antipodal pair. These contain half the
lifted initial area, with the entire t-neighbourhood of that
half on the chosen side. Apply Lévy to this half on the sphere
to obtain A(t) ≥ E(x,t).

If Vₜ contains a path joining antipodes, it contains a simple
closed antipodally invariant curve. Indeed take a simple
polygonal path inside this open set joining antipodes, and
a shortest subarc whose endpoints are antipodes. This arc
and its negative meet just at their ends. The two resulting
Jordan discs are exchanged by the antipodal map. Otherwise
the restriction to a closed disc would contradict the
[Brouwer fixed point theorem](https://mathworld.wolfram.com/BrouwerFixedPointTheorem.html).

Now for any t < r of this second kind, take the complement
of Vᵣ on one side of the curve. Its open (r−t)-neighbourhood
stays on this side and outside Vₜ. Lévy gives

    E(1−A(r),r−t) ≤ 1−A(t),
    asin A(r) ≥ asin A(t) + r−t.

For areas u ≤ 1/2 the speed √(1−u²) of this last evolution
is at least √(u(2−u)), the speed of cap expansion. Equivalently
integrate the reciprocal speeds from A(t) to A(r). This gives
A(r) ≥ E(A(t),r−t).

The second case, once present, persists as t increases. At
its onset t₀ we have A(t) ≥ E(x,t₀) for all t > t₀ by
monotonicity and the first case, also when t₀ = 0. Apply the
second case and let t decrease to t₀. Since cap radii add,
A(r) ≥ E(x,r). If the onset is r itself, simply use the first
case up to r. This proves the claim.

## 5. Verification

Run the [checker](expansion.py) in this directory.

    python3 -B expansion.py

It takes strict area bounds from 039b, uses the directed
enclosures of [002](../enclosures.py), checks the cap bound,
and truncates (2) after 24 terms using a geometric tail with
the next denominator. All floor operations used in (1) and
(3) are checked at both endpoints. For 45° it uses only the
mean count of expanded islands. The single-lens argument of
§3 need not hold at that distance.
