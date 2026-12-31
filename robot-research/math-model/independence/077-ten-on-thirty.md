# Ten mutually nonorthogonal rays out of thirty

**Theorem.** Take thirty distinct rays in real three-space, each
belonging to at least one orthogonal triple of the family. If there
are at most **73 perpendicular pairs**, then ten of the rays are
mutually nonorthogonal.

This is an independence bound. The ten need not meet every basis.
No uncolourability hypothesis or enumeration of graphs is used.
The [short arithmetic check](ten.py) uses directed rounding.

A first average gives the result through 72 pairs. To get 73, compare
neighbouring angular gaps **at both ends of a right angle**. Where the
gaps disagree we can sometimes add the weaker ray to the winners.
The key is to make all these additions compatible with each other.

## 1. The first average

For a uniform random pole p, use the strength |p·x| of a unit
representative of x. Ignore the null set of ties. A winner beats
all its perpendicular neighbours. The winners form an independent
set in the perpendicularity graph.

At each ray x split the projective circle x⊥ of length π at the
neighbours. By the calculation in [001](../pentagon-loss/001-pentagon-loss.md)
the probability of winning is

    Q(x) = 1 − Σ f(t),        f(t) = (2/π) asin(sin(t/2)/√2),

summing over gaps of length t. Choose one incident basis at x.
Its two mates divide the circle into halves of length π/2.
A half with k gaps contributes at most

    G(k) = k f(π/(2k))

to the sum by concavity. G is itself increasing and concave on
[1,∞), by differentiating or using the perspective of f.

Write m for the number of perpendicular pairs. Across the thirty
rays there are 60 halves and 2m gaps. Use the affine upper bound
G(2)+(k−2)(G(3)−G(2)) at integer k. At m = 73 this gives

    Σ Q(x) ≥ 30 − 34 G(2) − 26 G(3) = 9 − ε,
    0.001366327 < ε < 0.001366329.

Each pair fewer improves this by 2(G(3)−G(2)) > 0.00524.
Thus suppose m = 73 and no independent ten exists. Even one half
with k = 1 costs more than 0.01292 in the affine bound. A half
with k ≥ 4 costs at least 0.0017238. Both are impossible.

There are therefore 34 halves with two gaps each and 26 with three.
Label their gaps **long** and **short** respectively, with target
angles 45° and 30°. The labels use only the counts. For a gap of
actual size t and target g put

    P(t,g) = f(g) + (t−g) f′(g) − f(t) ≥ 0.

Then Σ Q(x) = 9−ε + Σ P(t,g). Every gap exceeds 8°. Indeed if
one is at most 8° the loss in its half, even with the remaining
gaps equal, is at least

    G(k) − f(8°) − (k−1) f((90°−8°)/(k−1)) > 0.001367

for k = 2 or 3. Angles in derivatives are in radians.

## 2. Comparing gaps across an edge

For x perpendicular to y, take either adjacent gap at y's position
on x⊥, and either adjacent gap at x's position on y⊥. There are
four comparisons. Consider each comparison of different labels.
Name the ends so the gap at x is long with size A, and the gap
at y is short with size B.

Fix a sign for x and take the sign of a unit common normal z so
that the short gap runs from x towards z. Take the sign of y so
that the long gap runs from y towards z. The four choices of gaps
correspond to four sign sectors. Work in the projective chart

    p ∼ x + (1+h)y + t z.

Use auxiliary angles a,b satisfying

    0 < b < a ≤ 43°,     a ≤ A,    b ≥ B,    a ≤ 2B.

The following triangular region will be used only with b ≥ 32°
and with maximum h less than 0.04.

    h > 0,     tan(b/2) + h csc b < t < tan(a/2) − h cot a.     (1)

At every point of (1) we may **add x** to all the winners.

* The ray y beats x. In x⊥ the next neighbour along the long gap
  has strength proportional to (1+h)cos A + t sin A < 1. This
  follows first at a by (1), then at A since the projection angle
  atan(t/(1+h)) is below a/2. At the opposite end the adjacent
  gap A′ exceeds 8° and is at most 90°. The value
  (1+h)cos A′ − t sin A′ is below 1 since
  1.04 cos(8°) − 0.28 sin(8°) < 1 and t > tan(16°) > 0.28.
  It is above −1 since t < 1. These two neighbours bound the
  remaining arc, so **only y beats x among its neighbours**.
* In y⊥ the next ray w from x across the short gap has strength
  proportional to cos B + t sin B. It exceeds 1+h by (1), first
  at b, then at B since atan t < a/2 ≤ B ≤ b. Thus y is no
  winner. In particular x has no winning neighbour.

**Simultaneous additions.** If two additions were perpendicular,
call the weaker one x. The stronger one must be its unique stronger
neighbour y. Then w must be the unique stronger neighbour of y.
But in y⊥ the projection is strictly between x and w, since
0 < atan t < B. Thus the gap at w's position facing the projection
is precisely the **short** gap B. To add y by the same rule this
gap must be **long**. This contradiction proves compatibility.

There is no double counting of an added ray. Its stronger neighbour
is unique, and the signs of the pole pick out the two adjacent gaps.
The same reasoning permits us to use just one subtriangle (1) for
each comparison, with the angles fixed before sampling the pole.

## 3. How much one comparison adds

For each different-label comparison, charge one fourth of each
gap's cost to that comparison. A gap has two endpoints and two
comparisons there, so total charges do not exceed Σ P.

**Local bound.** The two charges and the probability of (1)
together exceed **0.000057**. An empty region may be used where
the charges already suffice.

Here are the formulas and the full interval test. Write

    U = tan(a/2),      W = tan(b/2),     d = (U−W)/(cot a+csc b).

The triangle in (h,t) has area (U−W)d/2 and maximum h equal to d.
The density of a uniform pole in the chart is

    (1+(1+h)²+t²)^(−3/2)/(2π).

In a uniform planar triangle as in (1), the means of h and h²
are d/3 and d²/6. Bound t² by U². Jensen's inequality for the
convex decreasing function u ↦ u^(−3/2) gives the probability bound

    (U−W)d / (4π (2+2d/3+d²/6+U²)^(3/2)).                       (2)

The charge P(t,g)/4 increases away from g. This settles A outside
[36°,54°] or B outside [19°,40°] by the four endpoint checks.
For a rectangle of remaining angles use the minimum charge in
each interval, and try the same triangle on the entire rectangle,

    a = min(lower A, 43°, 2 lower B),     b = max(upper B, 32°).

Use zero if b ≥ a. Otherwise check d < 0.04 and use (2). Bisect
both intervals if the lower bound is insufficient. Running

    python3 -B ten.py

checks the strict inequalities on 3,100 final rectangles with
[fixed-point enclosures](../enclosures.py). The numerical slack is
small enough that using just the minimum density over a large
enclosing rectangle would change the argument.

## 4. Counting comparisons

Write k for the number of degree-six rays. There are n₅ = 26−2k
degree-five rays and the rest have degree four. At an endpoint
of an edge its two adjacent gap labels can be both long, both
short or mixed. A degree-five ray has two mixed endpoints, two
with both short and one with both long.

Let q count edges mixed at exactly one end and r edges with two
long gaps at one end and two short at the other. The total M of
different-label comparisons is

    M = 2 n₅ + q + 4r.

Indeed an edge with at least one mixed end contributes two.
Let e count edges internal to the k degree-six rays. Their
6k−2e edges to other rays can use at most 2n₅ endpoints with
both short. Each remaining edge counts towards q or r. Thus

    M ≥ max(2 n₅, 6k−2e).

There is no four-cycle, since two different rays have at most
one common perpendicular. Counting pairs of neighbours inside
the k rays and using Cauchy gives

    4e² − 2ke ≤ k²(k−1).

With integer e the displayed bound on M is at least 24 for each
k from 0 to 13. For example k = 7 already gives 2 n₅ = 24,
and for k = 8,9 one has e ≤ 12,15 respectively.

The expected number of winners together with all additions is
therefore greater than

    9 − 0.001367 + 24 · 0.000057 > 9.

This proves the theorem.
