# Blocked candidates and three winners at twelve bases

**Theorem, computer-assisted.** Take 29 or 30 distinct real rays
covered by twelve listed bases, each ray occurring once or twice.
Require one selection per listed base and forbid selecting perpendicular
pairs. Assume ray-critical uncolourability. Let E count perpendicular
pairs outside the listed bases.

* At **29 rays**, E ≥ 25 with just two possible exceptions,
  [flat12 lines 1 and 2](../flat-data/flat12.txt#L1), where E ≥ 24.
* At **30 rays**, E ≥ 27 with just two possible exceptions,
  described below, where E ≥ 26.

In particular, at 29 rays any equality case E = 24 must have five
loose bases, a five-cycle of intersecting bases and two more bases
attached to different vertices of that cycle. There are **no**
extra pairs between shared rays in these two patterns. Indeed each
pair of shared rays either meets in a base or is joined by a path
of length at most three in the graph of pairs in bases. At distance
two the perpendicularity would force the two listed bases using
the intermediate ray to be the same by uniqueness of the common
perpendicular. At distance three it would form a four-cycle.

Here a loose base has only private rays, those occurring once.
A centre occurs twice. At a centre record the numbers of other
centres in its two bases, larger first. These give its two-digit
code. The two possible 30-ray exceptions have code multisets

    10 20 20 20 21 22,        11 11 11 20 21 21.

The first new estimate saves a charge on any centre incident to
a wholly shared base. The second bounds the probability of three
simultaneous winners at a deleted loose base, with no restriction
on their angles. Applying both to 29 rays raises the bound on
lines **3,14** from 24 to 25 and on line **16** from 25 to 26.
A six-cycle estimate completes the stated 30-ray results. These
are necessary conditions. No exception is known to be possible.

## 1. Removing unavailable candidates

Use the notation of [046f](../winner-backup/046f-both-mates-and-high-rays.md).
At each ray x let m count extra neighbours. Let z count centre mates
in the listed bases. Write

    M = Σ_centres m,       d = 2E−M,         H = Σ_private (m−2)₊,
    R = Σ_centres incident to a wholly shared base min(m,2).

In R include any one centre just once. Let o count the simple odd
cycles in the graph on bases joined when they share a centre.
Write U for the centre prices of 046f §2, D and D′ for the savings
of 046f §3 in a base. Use units of 10⁻⁷. The inequalities we use are

    10⁷ ≤ 155524 d − 129284 H + Σ_centres U − Σ_bases D,             (1)
    25·10⁷ ≤ 25·145450 d − 63500 H + 17 Σ_centres U − 17 Σ_bases D′
               + 8 (446582 M + 122963 Σ_centres z − 57000 R)
               + 25·48530 o.                                         (2)

The only change to 046f is the deduction **57000 R** in (2).
It applies at any order and base count under the same flatness and
private savings hypotheses. Ray criticality supplies m ≥ 1 for
private rays and centres with z ≤ 1 by 046f §1.

Take the candidates of [045c §3](../threshold/045c-counting-shared-rays-once.md),
the rays with absolute projection on a uniform direction p greater
than a = 1/√3. Mark a ray if it is the only candidate of some base.
At a centre x the candidate proof charges

* half per extra neighbour also a candidate, when x is a candidate,
* a further half if x is marked and paired to another centre
  candidate in some base.

When x and z are candidates of one base and z is marked, **discard
all extra pairs incident to x in this experiment**. The other base
of z forces z, hence x is unavailable. Deleting all such prohibitions
still gives an impossible parity choice. Thus the proof of 045c
continues to apply with these pairs discarded. We keep all private
charges unchanged and here claim only the half at x on such pairs.

Suppose B = {x,z,w} consists of centres. For a given x use only one
such B. Write C(z) for half the probability, in our units, that x,z
are candidates and z is marked. It is at most 122963 by 045c §4.
For an extra neighbour y of x, write H(z,y) for the corresponding
half probability with y also a candidate. The two charges C(z),C(w)
in this base are directed towards x, so no other choice of x uses
them. The events for H(z,y),H(w,y) are disjoint, since a base cannot
have three candidates.

We prove below that for every y

    C(z) − 2H(z,y) + C(w) − 2H(w,y) ≤ 131713 ≤ 2(122963−57000).    (3)

If m = 1 use this once, keeping the original price for the unused
half of each C. If m ≥ 2 use it for any two neighbours, with
half weight each. In both cases the gain from the reduced half
charges and the unused part of the two prices is at least
57000 min(m,2). All extra half charges are counted at their
respective ends only. This proves (2).

## 2. A two-angle calculation for (3)

Take z vertical and orient p to have t = p·z positive. Orient y,w
so y = z cos b + w sin b with b in [0,π/2]. For the other summand
in (3) the corresponding angle is π/2−b. Put r = √(1−t²). We need

    a < t < √(1−a²),       α = acos(a/r) in (0,π/4).

The azimuth of p in the x,w plane modulo π is uniform. To have
x a candidate take it in (−α,α) about x. The condition that z be
marked removes the arcs of half-width α about its mates in the
other base, leaving length π/2−2α per period π/2.

At azimuth θ modulo π there are two equally likely signs of the
horizontal part. The projections on y are t cos b ± r sin θ sin b.
If either has absolute value above a, the contribution to C(z)−2H(z,y)
at this azimuth is nonpositive. Otherwise we need

    |sin θ| ≤ (a−t cos b)/(r sin b).

For b = 0 the contribution is nonpositive everywhere. For positive
b let φ be arcsine of the right side clipped to [0,1]. Intersect
the central interval with the marking region. Its length is at
most twice min(α, π/4−α, φ), since it spans at most one period.
Integrate in t, whose density is one. Thus

    C(z) − 2H(z,y) ≤ (10⁷/π) ∫ min(α, π/4−α, φ) dt.                 (4)

Use the angular grid of spacing π/(4n), n = 512. With c = cos α
the argument of the clipped arcsine is

    (c − √(3c²−1) cos b)/sin b.

It increases with b because √(3c²−1) ≥ c and is convex in c.
On each cell use the upper b endpoint and maximise over the two
α endpoints. The grid for t uses exactly t = √(3c²−1)/(√3 c).
The function `marker_bound` in [blocked_candidates.py](blocked_candidates.py)
rounds φ up to an angular grid point using lower bounds on the
sine, and sums upper rectangles using [enclosures.py](../enclosures.py).
Pairing the two complementary b cells gives the integer 131713.

## 3. Three winners without a restriction on their angles

**Lemma.** Take three axes eᵢ of a real orthonormal frame. Let
xᵢ be a ray perpendicular to eᵢ, and prescribe one orthonormal
basis containing each xᵢ. For k of the three targets also allow
a second basis containing it. Say a ray wins when its absolute
projection on p is largest in one of its prescribed bases. The
joint probability that all xᵢ win is bounded as follows.

| k | 0 | 1 | 2 | 3 |
|---:|---:|---:|---:|---:|
| J(k), in units of 10⁻⁷ | 490000 | 550000 | 590000 | 630000 |

The prescribed
bases at different targets need no relation to the frame.

If any two targets have absolute overlap at most 17/100, use
[057m §2](../type-costs/057m-four-blockers.md). The joint event of
that pair costs at most the mean of their two prices, 387434 at a
single-basis target and 528899 at a double-basis target. The stated
bounds follow. For the other cases split by the winning axis eᵢ.
Then split again by the sign of (p·eᵢ)(p·xᵢ) and by which projection
is smaller in absolute value.

* If the axis is weaker use 155524/2.
* If the target is weaker use 155524/2 or 234938/2 according to
  whether it has one or two prescribed bases.

These are the two reflection bounds of
[057l §1](../type-costs/057l-three-signed-winners.md). For each
piece independently we also bound the area of directions where
all three targets have strength at least a. Take the smaller
of the two bounds.

### Computing the area upper bounds

With the winning axis first in cyclic order, orient the axes and
targets so their coordinates are

    (0,c₁,s₁),    (s₂,0,c₂),    (c₃,±s₃,0).

Here cᵢ,sᵢ are the cosine and sine of an angle in [0,π/2].
One sign suffices since the six nonzero positions form a cycle
on the three axes and the three targets. Row and column sign
changes can make any five consecutive entries nonnegative,
including when entries vanish. The remaining sign is their sign
product if all are nonzero. We use both signs throughout.

Orient p towards the winning axis, and write p proportional to
(1,u,v) with |u|,|v| ≤ 1. Its probability density in the square
is 1/(2π(1+u²+v²)^(3/2)) by radial projection, including the
antipodal copy. Put

    X = c₁u+s₁v,      Y = s₂+c₂v,        Z = c₃±s₃u.

Each of X,Y,Z must have three times its square at least 1+u²+v².
The sign and order at the first contact are the sign of X and
the comparison of |X| with one. Rotate the target indices cyclically
to test each possible winning axis. For each k add the k largest
increases in the three bounds when allowing a second basis.

The [integer checker](joint_wins.cpp) subdivides the half-angle
tangents on [0,1] into dyadic intervals. At depth ℓ use width
2^−ℓ and allow the first angle to be the smallest by a cyclic
choice of initial indexing. For a tangent t the two coefficients
(1−t²)/(1+t²), 2t/(1+t²) are monotone. Bound them by endpoint
values rounded outwards at scale 2²⁰. Choose D = max(8,2^ℓ)
and use a grid of width 1/D on the u,v square. Enclose each
linear form by its interval endpoints, keeping a cell whenever
the separate tests could hold. Use bit sets for intersection.

For the measure of a cell let n/D² be the minimum of 1+u²+v².
Use the maximum density on the cell with 2π ≥ 6.28318 and
√n bounded below by an integer multiple of 1/4096. Check this
integer by squaring. Sum upper bounds in units of 10⁻⁷/4096.
At D ≤ 256, squared tests of the linear forms and the measure
denominator fit in signed 64 bits. The measure numerator uses
128 bits. The verifier bisects every angle in each unresolved box.
Depth eight suffices.

## 4. A deleted loose base

Suppose the number δ of private rays with m = 1 is three,
all in one loose base B, and H = 0. Call their three extra
neighbours targets. They are distinct since any ray perpendicular
to two members of B would be its third ray. Delete B and its rays.
Every colouring of the remainder must select all targets, since
a target receiving zero would allow its neighbour to restore B.

Take ordinary winners in this remainder. Select the centres
winning any base and then the private winners in still uncovered
bases. Any conflict is between winners, either on an extra pair
or among centres sharing a base. Its weaker endpoint contributes
to the raw winner charge of 046f §2. If there is no conflict,
each target must win. Moreover **a target belonging to a wholly
shared base must win that specific base**, since its winner is
selected too.

Let j of the targets be centres and k of those have no wholly
shared base. With m′ the centre extra degree after deletion, we get

    10⁷ ≤ Σ_centres U(m′) + 155524(d−6+j) + J(k).                    (5)

Indeed d loses three at B and one at each private target.
The remaining private rays all have extra degree at most two.
No comparison transfers are used here. If m′ = 0 at code 00
or 10, use 0 or 155524 respectively, the raw bounds with zero
or one possible blocker. The other prices in 046f remain valid.

## 5. A six-cycle at order thirty

We give a second correction to (2) when no deductions of §1
are in use. For a centre let α be the angle between the two mate
frames, folded into [0,π/4]. Set F = cos²(2α) and g(F) = F+F²/3.
Then **each** directed marker charge priced at 122963 can be
reduced by 40000 g(F).

Indeed by [045 §3](../threshold/045-two-averages.md) its price is

    10⁷ (h₀ − h(α) − h(π/2−α))/2.

On [0,π/2] write τ(u) = √(1−sec²(u/2)/3). Then

    h″(u) = sec²(u/2) tan(u/2) / (6π τ(u)).

This function is convex. The factors are nonnegative, increasing
and convex, using concavity of τ. At π/4 the value exceeds 0.032,
using tan(π/8) > 0.414, sec²(π/8) > 1.17 and τ(π/4) < 0.79.
Thus h(α)+h(π/2−α) exceeds its minimum by at least 0.032 b²,
where b = π/4−α, by integrating the sum of the second derivatives.
Now 4b² = (arcsin √F)² ≥ g(F), giving the claim.

The pattern here has six centres all of code 11, hence a single
six-cycle and six loose bases. Suppose E = 26. The finite degree
check of §6 leaves just the rows below. The residuals are the
right sides of (1) and (2) minus the left sides, dividing the
second by 25.

| M | H | δ | Residual 1 | Residual 2 |
|---:|---:|---:|---:|---:|
| 6 | 0 | 2 | 148401 | 1371034/25 |
| 6 | 1 | 3 | 1535 | 1022631/25 |

At the centres every m must be one. Otherwise one is zero,
costing at least 136856 in the maximised sum of U, too much
for (2). The six-cycle inequality of
[031d](../flat-continuation/031d-contact-triangles.md) gives
Σ F ≥ 0.920 on the six centres. Hence Σ g(F) ≥ q = 0.920+0.920²/18.
Each centre has two directed marker charges. Deduct at least
80000 q from the candidate estimate.

If any private ray of m = 1 is on the ring, take its own savings
from the 11,11 row of 046f §3 and the minimum possible savings
for δ−1 others. The two residuals cannot accommodate this and
the marker deduction, as checked by `six_cycle`.

Otherwise the ring centres have no transfer requests from private
replacements. At each of them we can use the raw cost

    2·155524 + 234938 − 120000 g(F).

Each of the two centre mates can beat a winner only when it wins
the other base. Such a loss costs at most 155524−60000 g(F)
by [046c §1](../winner-backup/046c-six-cycle-savings.md), keeping
the bound 0.024 b² before using 4b² ≥ g(F). The one extra neighbour
costs at most 234938. Thus relative to 535000 per centre the raw
saving is at least 120000 q − 6·10986. Combined with the marker
deduction, (2) saves more than 58000 after dividing by 25.
This excludes both rows.

## 6. Reproduction and degree bounds

Run in this directory with assertions enabled.

    g++ -std=c++17 -O3 joint_wins.cpp -o /tmp/ks-joint-wins
    /tmp/ks-joint-wins
    python3 -B blocked_candidates.py

After the small-overlap and cyclic tests the box counts for §3
are 2,10,50,216,673,1130,2738,5291,2622. The largest accepted
bounds for the four columns are 489999,549955,589662,629369.

Use the 53 patterns on 29 rays from [flat-data](../flat-data/README.md)
and its graph generator for the 28 patterns on 30 rays.
Take E = 24 through 30. Smaller values are excluded by
[046b](../winner-backup/046b-sinks-and-candidates.md).
For p private rays take 3 ≤ M ≤ 2E−p by
[041h](../matching/041h-shared-pair.md) and m ≥ 1.
For each fixed M, H need only run from max(0,d−2p) until
δ = 2p+H−d exceeds p.

For each of (1),(2) separately, maximise the sum of the centre
terms at fixed M by adjoining one code at a time and keeping the
best value per total. Use 0 ≤ m ≤ 25 since each centre has four
mates, and require m ≥ 1 at z ≤ 1. The largest possible M being
tested is 38. Minimise the savings in a second recurrence, adding
one base at a time and keeping the least sum per number of private
rays with m = 1. Where H = 0 and δ = 3, try the same recurrence
allowing at most two such rays in each base. If this fails, require
(5), maximising over centre degrees, j and k by also recording
which type of target is used at each step. No arrangement of extra
pairs is enumerated.

Here are counts by the resulting lower bound. Before uses 046f
with the same degree totals, without §§1–5.

| Rays | Test | 24 | 25 | 26 | 27 | 28 | 29 | 30 |
|---:|:---|---:|---:|---:|---:|---:|---:|---:|
| 29 | Before | 4 | 17 | 19 | 9 | 4 | 0 | 0 |
| 29 | After | 2 | 18 | 20 | 9 | 4 | 0 | 0 |
| 30 | Before | 0 | 0 | 4 | 12 | 8 | 3 | 1 |
| 30 | After | 0 | 0 | 2 | 14 | 8 | 3 | 1 |

A list on at most thirty rays with **all** geometric bases may
also use the restrictions here after taking a ray-critical subsystem,
provided the order, number of bases and flatness used in the theorem
are those of that subsystem.
