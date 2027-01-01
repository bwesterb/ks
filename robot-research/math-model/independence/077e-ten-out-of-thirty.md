# Ten independent rays out of thirty, with no restriction on right angles

**Theorem, computer-assisted local inequalities.** Among thirty
distinct rays in real three-space, each in an orthogonal triple of
the family, **ten are mutually nonorthogonal**.

Thus every ray-critical real KS system on thirty rays admits
a selection meeting at least ten bases. For example, with twelve
geometric bases such a selection of ten can contain **at most
one** ray occurring twice. Two would already meet every basis.
The distinction between counting selected rays and counting
bases hit is essential. The theorem does not prove a lower
bound of 31 for KS systems.

This closes the gap of 75 to 79 right angles between
[077b](077b-seventy-four-right-angles.md) and
[077c](077c-eighty-right-angles.md). The proof works for
**all edge counts at once**. It checks inequalities on the
circle of neighbours of a single ray. No incidence list or
placement of a thirty-ray configuration is enumerated.

Here is the idea. Assume every independent set has size at
most nine. Average a selection from a uniform pole. This
alone can come up short. There are also selections constructed
from each ray individually. Where the first average is small,
these other selections must be large. The proof adds their
inequalities with explicit nonnegative coefficients. It matters
that one can turn the pole a few degrees away from each ray,
and that one can admit some rays **outside** a 45° cap on
the arms of [077d](077d-counting-from-every-ray.md).

## 1. Three estimates and one local test

Write X for the family, n for its size and α for the largest
independent set. Use unit representatives and the acute angle
between their lines, allowing 90°. Let x ~ y mean x ⊥ y.
The neighbours of x form a circle of positions of circumference
180° in x⊥. Call two positions paired if they are 90° apart.
Each position is in at most one pair. Being paired is a
symmetric property across xy, equivalent to a basis containing
both. Use degrees in angle comparisons and radians in calculus.
All payments in the proof are **billionths**, with M = 10⁹.

The proof constructs numbers Wₓ, Rₓ, Dₓ satisfying

    Σ Wₓ ≤ M α,
    Σ Rₓ ≤ n [ (n−1) g + (α−1) C + Z ],
    Σ Dₓ ≤ (α−1) Σ γₓ.                                          (1)

Here W comes from the uniform pole including some simultaneous
additions. R sums a kernel of pairwise angles using caps and
Legendre polynomials. D transfers estimates on selections
along arms. The constants are

    g = 15732,     C = 145792 + 242656 + 16888 = 405336,
    Z = 54904 + 86678 + 9802 + 2418 + 10661 = 164463,
    0 ≤ γₓ ≤ 324885.

We also transfer a signed amount Eₓᵧ across each perpendicular
pair with Eₓᵧ = −Eᵧₓ. The single-circle test is

    Wₓ + Rₓ + Dₓ + Σ_{y ~ x} Eₓᵧ
        ≥ 300005000 + 29g + 8C + Z + 8γₓ.                          (2)

The coefficients of E, the comparison prices and the other
coefficients below are given explicitly in the two short
programs in §6. They were found by linear optimisation.
Only their verification enters the proof.

For n = 30, α ≤ 9 would now imply **9 ≥ 9.00015** by summing
(2) and applying (1). More generally the same test proves

    M α ≥ n [ 300005000 − (n−30)g − (α−9)(C + mean γₓ) ].         (3)

For instance α > 0.30 n through thirty covered rays, by
assuming the opposite. In particular α ≥ n/3 whenever n is
divisible by three in that range.

## 2. Winners and simultaneous additions

Choose a uniform pole p. A winner x has |p·x| larger than
|p·y| for every y ~ x. Winners are independent. Ignore ties,
which have probability zero. The first contribution to Wₓ is
the winning probability multiplied by M. As in
[077 §1](077-ten-on-thirty.md), this is

    M (1 − Σ f(t)),      f(t) = (2/π) asin(sin(t/2)/√2),

summing over the gaps between consecutive positions on x⊥.
Every gap is at most 90° since the circle contains a pair.

Call a gap long if it exceeds **39°**, short otherwise. At
xy compare either of the two gaps next to y on x⊥ with
either of the two gaps next to x on y⊥. For a comparison
of unlike kinds name the ends so A is long at x and B is
short at y. Skip the addition if the other gap A′ at x is
less than 5°. We still account for skipped comparisons below.

Orient the orthogonal axes x,y,z so that A runs from y
towards z, B from x towards z, and use the chart

    p ∼ x + (1+h)y + t z.

Choose parameters satisfying, for τ = tan(7.5°),

    0 < s ≤ sin B,            W ≥ max(τ,tan(B/2)),
    W < U ≤ min(tan(A/2),(sin B + τ)/cos B),      U < 1,
    λ ≥ (1−U²)/(2U).

Take an empty region if no parameters are used. Otherwise take

    h > 0,          W + h/s < t < U − λh,
    h < sec(5°) − 1 + t tan(5°).                               (4)

We may **add x**. The ray y beats x. The neighbour from y
across A loses to x, since

    (1+h)cos A + t sin A < 1.

Indeed this holds at 2 atan U by the upper bound in (4),
and the left side decreases from there to A. On the other
side −1 < (1+h)cos A′ − t sin A′ < 1 by the clip in (4),
t < 1 and A′ ≥ 5°. Those two endpoints bound the absolute
strengths on the remaining arc. Thus y is the unique stronger
neighbour of x. The neighbour w of y across B beats y, since

    cos B + t sin B > 1+h.

In particular no winner conflicts with x.

Suppose two additions conflict and x is the weaker one.
Then y is the other and w is its unique stronger neighbour.
If atan t < B, the gap facing the projection at w on y⊥ is
the short gap B. Adding y requires it to be long. If atan t
is at least B, the new chart coordinate transverse to y,w
has magnitude

    (t cos B − sin B)/(1+h) < τ,

whereas every addition needs a transverse coordinate above τ.
This also explains the second upper bound on U. Hence all
additions are compatible. The sole stronger neighbour and the
signs in the chart determine the comparison for each added ray.

### Pricing a comparison

Put

    d = (U−W)/(λ+1/s),         m = U−λd,
    J = 2 + 2d/3 + d²/6 + (U²+W²+m²+Um+UW+Wm)/6.

If s ≤ tan(5°), use D = ∞. Otherwise put

    D = (sec(5°)−1 + W tan(5°))/(1−tan(5°)/s).

The clip in (4) holds whenever h < D. As in 077b §2,
the following is a lower bound for M times the probability,
using zero if the bracket is negative.

    M (U−W)d/(4π) · [ J^(−3/2)
        − (1−D/d)₊² (2+2D+W²)^(−3/2) ].                       (5)

The triangle before clipping has vertices (0,W), (0,U),
(d,m). The mean squared norm in the chart is J. Apply
Jensen to its power −3/2 in the spherical density, then
subtract the indicated upper bound for the similar top
triangle. The density factor is 1/(2π) for projective area.

For each paired status use two functions u(A) and v(B).
For skipped comparisons replace u(A) by a special u*. The
checker ensures u(A)+v(B) is at most (5) for every comparison,
and u*+v(B) ≤ 0. Add u to Wₓ and v to Wᵧ. This proves the
first inequality of (1). At one end of an edge, if the
opposite end has l long gaps, add **2−l copies** of each
local long price and **l copies** of each local short price.
This rule includes the test for skipping on the long side.

## 3. Moving caps and a nonnegative pair kernel

For a fixed x turn the pole a small angle h from x in a
uniform random azimuth. The open cap |p·y| > 1/√2 gives
an independent set containing x. For t the angle from x to y,
write Kₕ(t) for the probability of including y. Here h is
3°, 4° or 5°. This probability is one up to 45°−h, zero
from 45°+h onwards, and between these values is

    Kₕ(t) = acos((1/√2 − cos t cos h)/(sin t sin h))/π.

This follows by resolving y along x and in x⊥. In particular
Kₕ is decreasing in the middle interval, and for each x

    Σ_{y ≠ x} Kₕ(angle(x,y)) ≤ α−1.

Let Pⱼ be the Legendre polynomial normalised at one. Use the
nonnegative weights from CAP and LEG in the verifier, in the
order h = 3,4,5 and j = 4,6,8,22,30 respectively, whose sums
are C and Z in §1. Form the kernel

    R(t) = g + Σ cₕ Kₕ(t) − Σ zⱼ Pⱼ(cos t).

The verifier checks **R ≥ 0 everywhere**. The spherical
harmonic addition formula gives
Σ_{x,y} Pⱼ(x·y) ≥ 0, by summing a sum of products of the
same real harmonics at x and y. Even degrees give precisely
the polynomials of the acute angles. Thus the sum of R over
all ordered distinct pairs is bounded above by the second
right side in (1). The diagonal terms give the +Z.

Now use **only** the following contributions at x of degree d.

* Take d R(90°).
* For every unordered pair of positions on x⊥ **other than
  mates**, take twice R of their distance.

Their sum is Rₓ. All perpendicular pairs are already counted
by the first rule. Each other pair has just one possible
common perpendicular, so it is counted at most once in the
second rule. This proves the claimed inequality for Rₓ.

## 4. Counting from each ray

Choose a class i of each circle, one of 4,5,6. The choice
is local and specified in §5. Give that ray coefficient γᵢ
from the table

| i | 4 | 5 | 6 |
|---:|---:|---:|---:|
| γᵢ | 1079 | 206832 | 324885 |

Write γₓ for the coefficient of x. The following construction
first uses x as a selected centre, then exchanges the order
of summation so all the terms of (2) can be checked on the
circle x⊥.

### A selection centred at x

For each y ~ x, the other positions of y⊥ besides x form
the arm at y. Different arms have no common ray. From each
pair in that arm take the member nearest x, breaking ties
arbitrarily. Omit x's own pair. Take also all unpaired
positions other than x within **closed** distance 45° of x.
Write b(y,x) for the number taken on this arm. As in 077d
these choices together with x are independent. Indeed write
a chosen ray at angle t as

    cos(t) x + sin(t) a,

where a is a unit vector in x⊥ perpendicular to y. For
different arms at y and z, |a·a′| = |y·z| < 1, so a
perpendicularity would require

    1 = −tan(t) tan(t′) (a·a′).                                 (6)

It is safe within an arm to add any further unpaired
positions. On each arm use only the nearest unpaired position
strictly beyond 45° as a candidate, if one exists. Let
q(y,x) be its distance, or 90° if none exists. Let m(x,y)
be the smaller of the two gaps beside y on x⊥. At fixed
x let i be its class and p be the paired status of xy.

Use the nonnegative weights B(p,i,h) listed as B in the
verifier, all unspecified entries zero. The signed integer h
represents a cutoff |h| in degrees. Define

    L(h) = atan(1/√cos h)       for h > 0,
    L(h) = atan(1/cos h)        for h < 0.

A candidate qualifies for h when

    m(x,y) ≥ |h|     and     q(y,x) < L(h).

**Claim.** With b and q as above,

    Σ_{y ~ x} [ γₓ b(y,x) + Σ_{qualifying h} B(p,i,h) ]
          ≤ (α−1) γₓ.                                         (7)

For positive h add all candidates qualifying at any of their
cutoffs simultaneously. For each such candidate at y,

    |y·z| tan² q(y,x) < 1

for every other arm z, since |y·z| ≤ cos m(x,y). Applying
this to both ends of a potential conflict excludes (6).
The argument includes a candidate opposite a previously
chosen position at distance at most 45°. Thus the number
of added positions is at most α−1−Σ b. For their weight
multiply this bound by maxₚ Σ_{h>0} B(p,i,h).

For negative h the weaker bound |y·z| tan q(y,x) < 1 still
guarantees compatibility with every initial choice. To
choose mutually compatible candidates, take a uniform
direction in the **oriented** circle x⊥. For a qualifying
h use an open arc about the candidate's projected direction
a, of length a fraction ρₕ of the full turn. The fractions
are ARC[|h|]/100000. Include the candidate if the random
direction lies in any of its arcs. The finite check is

    cos(π(1−ρₕ−ρⱼ)) ≤ cos h cos j

for all pairs of negative cutoffs. Hence two admitted
projections have dot product greater than −cos h cos j
for the two admitting arcs. They cannot satisfy (6).

The probability of including a candidate is the largest
of its qualifying fractions, or zero. Thus its sum of
qualifying negative weights is at most that probability
times maxₚ Σ_{h<0} B(p,i,h)/ρₕ. Use the expectation of the
number admitted. The **sum** of the two maximum coefficients
for positive and negative h is at most γₓ, as verified by
rational arithmetic. This proves (7).

### Return all charges to individual circles

For every cutoff use

    [q < L(h)] − [m < |h|] ≤ [the candidate qualifies].

Insert the left side in (7). The first indicator can be read
on y⊥, the second on x⊥. Exchanging x and y in the terms
read on y⊥ gives the local sum

    Dₓ = Σ_{y ~ x} ( γᵧ b(x,y)
        + Σₕ B(p,class(y),h) [q(x,y) < L(h)]
        − Σₕ B(p,class(x),h) [m(x,y) < |h|] ).

All angles here are on x⊥. By (7) this proves the third
inequality of (1). The only external information needed per
position y is the class of y, and for the comparison prices
in §2 the count of long gaps at x's position on y⊥.

## 5. The local inequality

For each incidence x,y give y's position on x⊥ a state
(i,l) with i the class of x, l the number of long gaps
beside y. There are nine states in lexicographic order. Use
the skew matrix E in the verifier for the appropriate paired
status. Its entry from this state to the opposite state is
Eₓᵧ. It cancels with Eᵧₓ.

At each position **minimise over all nine opposite states**,
separately. For each one use its class in Dₓ and the count
of long gaps in the prices in Wₓ, and include the transfer E.
Any local lower bound obtained this way works simultaneously
for the whole family.

### Degree two to eight

Choose any paired positions to split the circle into halves
of 90° with a and b gaps, a ≤ b and a+b = d. Use class

    4 + [a>2] + [b>2].

Fold the two halves onto one interval and order the internal
positions. An A belongs only to the first half, B only to
the second, C to both. Try every word with a−1 occurrences
of A or C and b−1 occurrences of B or C. The two end positions
of the splitting pair are implicit. These data identify
**all** the paired positions, including any exact equalities
between halves.

In a half with j gaps put t₀ = 90°/j. Use the identity

    −Σ f(t) = −j f(t₀) + Σ [ f(t₀) + (t−t₀) f′(t₀) − f(t) ].

The bracket is nonnegative, decreasing then increasing about
t₀. Combine M times the bracket with 2R(t) on each consecutive
gap unless j = 1, when the endpoints are mates. Count the
remaining nonconsecutive nonmate pairs directly. At degree
two there are no such terms.

### Degree at least nine

Use class 6 always. Replace the tangent above by the tangent
at zero, of slope 1/(π√2). The constant contribution to Wₓ
before the gap slacks and comparison prices is M(1−1/√2).
For the two adjacent gaps u,v at a position, take

* half the tangent slack of each gap, in billionths,
* R of each gap strictly below 90°, plus R(90°) once,
* 2R of the distance between the preceding and following
  positions, unless these positions are paired,
* the minimum over opposite states described above, dropping
  positive candidate bonuses. For b use at least the number
  of adjacent gaps strictly below 45°, and at least one if
  the position is unpaired. The latter follows from the
  presence of the splitting pair. Two positions both strictly
  within 45° cannot be mates of each other.

Summing uses only pairs at cyclic separation one and two.
There is no double use of a kernel term. For **every** u,v
in [0°,90°] the expression is at least

    930000 + 15000 (u+v),                                      (8)

with u,v in degrees. The verifier checks a slightly weaker
expression on boxes, allowing either paired status and
dropping the two-step kernel wherever the box permits
u+v = 90°. Since Σ (u+v) = 360°, the bound for d ≥ 9 is
smallest at nine. Subtracting the right side of (2) leaves
at least 195759 in the chosen units.

## 6. Certificate and rounding

Run [all_thirty.py](all_thirty.py) in this directory with
standard Python and a C++20 compiler. It uses
[enclosures.py](../enclosures.py) and
[all_thirty.cpp](all_thirty.cpp). Keep assertions enabled.

    python3 -B all_thirty.py

The checker reserves **5000 billionths** at each vertex
over the constant 300000000. No saved search or optimisation
output is required. The degree table is

| d | Words | Boxes |
|---:|---:|---:|
| 2 | 1 | 1 |
| 3 | 1 | 1 |
| 4 | 4 | 3,242 |
| 5 | 6 | 1,892,110 |
| 6 | 21 | 686,705 |
| 7 | 35 | 22,435 |
| 8 | 116 | 46,246 |

For all larger degrees (8) takes 445 boxes.

**One-variable bounds.** A tick is 1/200 degree. Compute
intervals for sines and cosines of half-ticks by the addition
formula with outward rounding. In the small caps use
monotonicity and a lower bound for acos by inversion of the
cosine table. For the polynomial part of R use both endpoints
of each tick interval and subtract

    (tick in radians)² Σ j² zⱼ / 8.

Indeed the second derivative of Pⱼ(cos t) in absolute value
is at most j². The Legendre generating function factors into
(1−s exp(it))^(−1/2) and its conjugate, so its coefficient
of sʲ is a trigonometric polynomial with nonnegative Fourier
coefficients summing to one and frequencies at most j. The
stated error follows by linear interpolation. The smallest
certified kernel value is 4. In the gap slacks, after twenty
terms of asin at an argument at most 1/2, the positive tail
is at most 2^(−39) by a geometric series. Take the smaller
endpoint slack or zero if the minimum can be internal.

**Comparison prices.** For A take the left endpoint of its
tick interval, capping it at 55°. For B use its entire tick
interval with endpoints b₀,b₁. In §2 take s rounded down
from sin b₀ and W rounded up from max(τ,tan(b₁/2)). For U
round down using the capped A and b₀. Round λ up from
(1−U²)/(2U). These choices work simultaneously throughout
the two intervals. If s = 0 or U ≤ W take zero gain.
With fixed-point scale 10⁸, round d both ways, m and J
upwards, D downwards, and the clipped loss upwards. The
only floating-point operation supplies a starting estimate
for an integer square root corrected by exact comparisons.

The integer tables POINTS merely seed a short-gap price v₀
at each B interval. For each status compute, with H the lower
bound just obtained,

    u* = −max v₀,        uᵢ = minⱼ (Hᵢⱼ − v₀ⱼ),
    vⱼ = min(−u*, minᵢ (Hᵢⱼ − uᵢ)).

Since H is nonnegative, u* ≤ uᵢ. Thus a possibly skipped
comparison may use the skipped long price.

**Continuous coverage.** For the small degrees, write each
folded coordinate in ticks as integer part plus fractional
part. Replace the distinct fractional parts, including zero,
by their ranks starting at zero divided by 128. This preserves
every comparison of a coordinate difference with an integer
number of ticks, including equality. There are fewer than 128
coordinates. The same holds for any complementary distance
90° minus that difference. Consequently floor and ceiling
in whole ticks, including exact integral values, are unchanged.
The proof uses this ranking only to bound differences. It
does not replace actual angles in any trigonometric formula.

The matrix M in the program bounds each ranked difference
in units of 1/128 tick. Start with the order and total range.
A split at an integer c in these units uses ≤ c in one branch
and ≥ c+1 in the other. Propagate by adding difference bounds.
A negative cycle is inconsistent. Split a longest coordinate
interval, then if needed split at integer tick comparisons.
Use the complete intervening range of tick indices whenever a
value is still uncertain. For (8) ordinary closed subdivisions
of the two angles suffice.

For b at a position count all other pairs and the definitely
close unpaired positions. For q take the smallest upper distance
bound among the unpaired alternatives that might be beyond
45°. If none exist, use 90°. This is safe even if that
alternative turns out close. In this case b gains one and
its coefficient γ is at least the sum of all possible lost
bonuses at that position, verified in the program. For the
negative term in Dₓ use the lower bound on the smaller gap.
All remaining terms are bounded separately, with the nine
opposite states tested explicitly. A branch ends successfully
only at a nonnegative lower bound after reserving the margin
in (2), or an inconsistency of its difference bounds. This
proves (2).
