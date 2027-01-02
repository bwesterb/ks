# Fifteen bases off a prescribed ray

**Theorem, finite rational certificate.** Take any finite set
of distinct real rays in dimension three with all perpendicular
pairs imposed. Specify a ray u, adjoining it if necessary.
If at most **fifteen required bases omit u**, there is an
independent selection containing u that meets all but at
most one required basis.

There is **no order bound** or uncolourability hypothesis.
In particular at sixteen bases every covered ray has such
an extension. At seventeen bases every shared ray does.
This raises the fourteen of
[107zk](107zk-rotating-sectors.md) by permitting a small
overlap in the random sectors, then erasing one endpoint of
each conflict. We no longer assert coherence of all signs.

The underlying weighted result is independent of basis counts.
For nonnegative real weights w, some positive, let

    A = Σₓ w(x) xxᵀ,                λ = λmax(A),
    m = Σ_{x ⊥ y} min(w(x),w(y)),

using unit representatives and unordered pairs. If α(w) is
maximum independent weight then

    α(w) ≥ 0.871729 λ − 0.000527 m.                              (1)

On a support of **at most fifty rays** this implies

    α(w) ≥ 0.8666698 λ > (13/15) λ.                             (2)

The fraction matters here. All decimals in the proof stand for
exact rationals.

## 1. Paying for the overlapping sectors

There is a random subset of the rays, depending on any given
unit direction v, with the following simultaneous bounds,

    Pr(x included) ≥ 0.871729 (v·x)²,
    Pr(x and y included) ≤ 0.000527     for x ⊥ y.

Section 3 proves this assertion. Take v a top eigenvector
of A. For each perpendicular pair in the random set remove
the cheaper endpoint, breaking ties arbitrarily. Removing
the union of these endpoints costs at most the sum of their
weights counted edge by edge. Taking the expectation proves
(1). No independence of the random events is used.

For n ≤ 50 real rays there are at most 16n/5 perpendicular
pairs. For n ≥ 4 use
[104d](../projective-incidences/104d-seventy-five-on-thirty.md).
Its bound divided by n is increasing and is already below
16/5 at 50. For smaller n count all pairs. Apply the bound
to every level set {x : w(x) ≥ t} and integrate over t > 0.
Writing W = Σ w(x), this gives

    m ≤ 16W/5 ≤ 48λ/5,

where the second inequality uses W = trace A. Substituting
gives (2), since

    15 · 871729 − 144 · 527 = 13000047.

On thirty rays the same argument gives **0.8677765 λ**,
using at most 5n/2 pairs through n = 30.

## 2. Prescribing the ray

Of the t ≤ 15 bases omitting u, discard the slots perpendicular
to u. Give each remaining ray weight equal to its number of
remaining occurrences. We have at most 45 rays of positive
weight and

    uᵀAu = t

because each basis contributes one to this sum, even after
the removals. When t > 0, (2) gives independent weight
strictly above 13t/15 ≥ t−2. This hits at least t−1 of the
t bases since each is hit at most once. Adjoin u. This meets
all bases through u as well, and u alone suffices at t = 0.

**A distribution after prescribing.** On any set of at
most fifty rays one can obtain independent selections with
inclusion probabilities at least 0.8666698 (u·x)² at every
ray simultaneously, always adjoining u. Indeed delete u⊥
and apply (2) with every nonnegative w, using λ ≥ uᵀAu.
The convex hull of incidence vectors of independent sets
is downward closed within the nonnegative orthant, by
random thinning. If the vector of claimed lower bounds
were outside, a separating linear functional could be taken
nonnegative by replacing negative coefficients by zero.
Its maximum on independent sets is unchanged, and its
value on the target can only increase. This contradicts
the weighted lower bound. After obtaining the distribution,
add u whenever absent.

For example, consider **sixteen** bases off u with no
one-miss extension. The graph joining bases that can be
missed together with every other basis hit has no isolated
vertex, by applying the theorem after deleting any one
basis. It covers at least **fourteen vertices** by
disjoint edges and odd cycles. Indeed there are at most 48
covered rays. Apply [107zl §1](107zl-which-pairs-can-fail-together.md#1-counting-losses-and-using-halls-theorem)
to the new distribution without the coherence condition.
At δ = 1−0.8666698 the Hall deficiency is at most
48−6/δ < 3.

## 3. The angular calculation

Use [107zl §§2–3](107zl-which-pairs-can-fail-together.md)
with the following changes. The pole v is a sure inclusion
if present and v⊥ is omitted. Orient the other rays towards
v. For a ray x use coordinates

    r = log((v·x)/√(1−(v·x)²)),          z(r) = 1/(1+exp(−2r)).

Here z(r) is its squared projection. A perpendicular pair
with coordinates r,s has r+s ≤ 0 and azimuth distance

    π Q(r+s),        Q(t) = 1/2 + asin(exp t)/π.

In one row of the mixture, choose a uniform azimuth and
include a ray at r when its azimuth lies within π f(r)
of this centre, with 0 ≤ f ≤ 1. For a perpendicular pair
put b = f(r)+f(s), q = Q(r+s). Its simultaneous inclusion
probability is at most

    ((b−q)₊ + (b−2+q)₊) / 2
      = max(0, b−q, 2b−2) / 2.                                (3)

Indeed lift the two intervals for the uniform centre to
the line. Only translates at distances π q and π (2−q)
can contribute. At each distance the intersection length
is at most the positive part of the sum of half-widths
minus the distance. The equality uses q ≤ 1. If either
fraction is zero the true probability is zero.

### The certificate

Use [overlap_lengths.txt](overlap_lengths.txt) in the format of
107zl with **60 rows** and step h = 19/300. The first line
specifies row count, nominal scale and mass of the additional
constant sector of fraction 1/4. The mass of a regular row i
is its first integer, followed by that mass times the sector
fractions at jh, −i ≤ j ≤ i. Interpolate the fractions
linearly between these heights. Use zero strictly below
−ih and one strictly above ih. The total mass including
the constant sector is **100000000028**.

A linear program proposing the entries maximized 15 times
a common marginal factor minus 136 times a common bound on
pair overlaps. Only the rational verification below enters
the proof. Run here with Python 3 and assertions enabled,

    python3 -B sector_overlap.py

[sector_overlap.py](sector_overlap.py) reuses the angular
rounding in [sector_mix.py](sector_mix.py). As in 107zl,
for each height knot take the lower one-sided value of each
fraction. For z use an upper Taylor bound, with h²/16 added
at nonnegative knots to handle interpolation. The minimum
ratio rounded down in billionths is **871729911**.

For (3) use the lower table of Q from the midpoint tangents
of 107zl at this new step. Both tangent and exponential
bounds there apply since all arguments to the exponential
lie between −8 and 8. At each knot pair r = jh, s = kh
with j ≤ k, j+k ≤ 0, sum (3) times the row masses over
all rows containing both knots. A row outside this range
cannot contribute, since it must exclude one member of
the perpendicular pair. The constant sector cannot
contribute either. The sum divided by total mass is the
bound on the pair probability. There are **77,530**
row and knot-pair combinations. The maximum over knot
pairs rounded up in billionths is **526715**.

For clarity about the continuous range, split each square
of the grid along the diagonal where r+s crosses a knot.
On either triangle the fractions of each active row are
affine. Replace q by the affine interpolation of its
lower entries, which can only increase (3). Its right
side is now a maximum of affine functions, hence convex.
The sum over rows is bounded by the maximum over the
three corners. At a row boundary use its endpoint value
for the interior side, and zero pair cost on the exterior
side. The knot tests include the endpoint and all other
contributions are nonnegative. Beyond the grid one ray is
always excluded from each regular row when r+s ≤ 0.
Thus the two probability bounds of §1 hold everywhere.

## 4. Controls

In all three examples below, every direction can be
prescribed, **even an external one**. Impose all geometric
bases. A single is an independent selection missing just
one basis. The internal minimum counts singles containing
a prescribed ray. For the external minimum take all
planes spanned by at least two rays whose normal is absent,
count singles avoiding the plane, and minimize.

| Example | Bases | Singles | Internal minimum | External planes | Minimum on these planes |
|---|---:|---:|---:|---:|---:|
| Conway–Kochen 31 | 17 | 66 | 16 | 116 | 14 |
| Peres 33 | 16 | 200 | 58 | 184 | 50 |
| Cubic 39 | 16 | 1,096 | 244 | 363 | 307 |

A plane meeting at most one ray can be enlarged on the
given set to a plane through two rays. If the new normal
is present, use a single containing that normal.

Run `python3 -B sector_controls.py`. The
[checker](sector_controls.py) uses the same systems as
[085c](../three-poles/085c-which-triples-fit.md), checking
plane membership by exact determinants. Thus these controls
leave open the next threshold of sixteen bases off a ray.
