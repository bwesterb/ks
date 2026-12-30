# The centre of a bow-tie suppresses four private winners

Suppose eleven bases in a KS set consist of disjoint bow-ties and
loose bases. Count only rays in bases. If the numbers of extra edges
at the shared rays, in some order, are

    (2,2), (2,2,4), or (2,2,4,4),

then **at least 33 extra edges** are required, improving the 32 of
[011](../twelve-bases/011-bowtie-bound.md) for these profiles on
31, 30 and 29 rays. Other profiles are open. This uses the two incident
bases directly, without a lower bound for arbitrary forced zeros.

Use the winner selection, G and private bounds of 011. For m extra
neighbours at a private ray use the affine upper bound

    P(m) = 2 · 0.0155524 + (m−2) · 0.002624.

**Joint bound.** For a centre with two extra neighbours, the total
charge at it and the four private rays of its two bases is at most

    0.0469875 − 0.000650 + Σ_private P(m).

Indeed a private winner of a base cannot be selected if its centre
won the other base. We quantify this loss below. Using 0.0622096
for each remaining centre of extra degree four, summing with at most
64 extra edge ends gives 0.9999622 in each profile, a contradiction.

## The centre

Write s for the angle between the two bases about the centre, reduced
to [0,45°], and d = s/90°. In the azimuth notation of 011 the winning
region has period one, two arcs of length 1−u per period with centres
separated by d. Each blocker has length u. Its intersection length
is at most the minimum of

    u,   2−2u,   1−u+d,   1−d.

The third bound is a containing interval per period. For the last,
if u ≤ 1−d it is immediate. Otherwise the two winning arcs are
disjoint and the blocker can cover at most one arc or must span a
gap of length at least d−(1−u). Hence at most 1−d.
The minimum is the piecewise linear concave function starting at 0
with slope 1, dropping slope by 2 at (1+d)/2 and by 1 at 1−d,
in either order. Integrating two blockers as in 011 gives

    C(d) = 2G((1+d)/2) + G(1−d) − 2G(1).

It peaks at d = 1/3 by concavity. Outside s in [23°,37°] the centre
alone saves 0.000650 against 0.0469875.

## Each wing

Put the private winner on the first axis, the shared ray on the
second. Use coordinates (1,y,t) with 0 < y,t < 1 and choose signs
so the other base's private strengths are

    |cos s − t sin s|,    sin s + t cos s.

We only need one sign sector. Consider the quarter of blocker lines
through (0,cos θ,sin θ) with 0 < θ < 90°. Let F(θ) be f of 001,
namely G(θ/90°)/2. With k blockers in this quarter the winner charge
contribution before suppression is the sum of F on its k+1 gaps
minus F(90°), bounded by equal spacing. The same holds for the other
quarter. The affine P bound gives each quarter first increment
0.0155524 and subsequent increments 0.002624 even when extrapolated
to k=0. By concavity of the increments, k=0 or k≥3 saves over
0.0002 already, as checked at 0 and 3.

For k=1 or 2 let θ be the first blocker. Its spacing penalty is at least

    D(k,θ) = (k+1)F(90°/(k+1)) − F(θ) − k F((90°−θ)/k).

By convexity and the endpoint checks we save 0.0002 unless
θ lies between 20° and 52.5° for k=1, or 20° and 38° for k=2.

Inside these ranges the private ray is beaten by this blocker but
suppressed by the centre wherever

    y > max((1−t sin θ)/cos θ, sin s + t cos s).

Indeed t then lies between l = tan(θ/2) and h = (1−sin s)/cos s.
The first lower bound implies y ≥ √(1−t²). For t ≤ 1/2 the remaining
strength cos s − t sin s is below .86 since t ≥ tan 10°. For larger
t it is below .74 while h < 2/3. It stays nonnegative. Thus the
centre wins the other base throughout. This triangle below y=1 has
area (h−l)₊²/(2(cot θ + sec s)). Its probability on the projective
sphere is at least

    (h−l)₊² / (4π (cot θ + sec s) (2+h²)^(3/2))

by the density (1+y²+t²)^(−3/2)/(2π).

## Enclosure

Run [check.py](check.py) with Python 3. It divides s into half-degree
intervals and θ into quarter-degree intervals. It uses lower h and upper
l for the numerator and upper h, cot θ and sec s in the denominator.
It adds the spacing penalty only for θ ≥ 38°, where k must be 1
apart from a boundary already covered by the 0.0002 saving for k=2.
For each s interval the centre saving plus four times the least wing
saving exceeds 0.000676. These are directed arithmetic checks of a
hand argument.
