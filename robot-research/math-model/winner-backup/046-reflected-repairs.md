# Recovering a private ray by reflecting the winning direction

**Theorem.** Take distinct real rays in dimension three, covered by T
required orthogonal triples. Impose at most one 1 per perpendicular
pair and exactly one per required triple. Assume uncolourability and
that every ray belongs to one or two required bases. Call these rays
private and centres respectively. An extra pair is a perpendicular
pair in no required base. Write E for their number and m for the
number at a given ray.

Form the graph on the bases with one edge for each centre. Let w be
the number of centres, W the sum of binomial(degree,2) over bases and
D the sum of absolute degree differences over edges. At a centre let
a ≥ b count its centre mates in its two bases. Write cᵢⱼ for the number
of centres of type ij, meaning (a,b) = (i,j). Let p₁ count private
rays with m = 1, and H = Σ_private (m−2)₊. Then

    311048 E + 231628 W + 158840 w − 39710 D
       ≥ 10⁷ + 71000 p₁ + 129284 H + 13 c₀₀ + 7 c₁₀ + 10992 c₁₁.        (1)

The whole gain over [029b](../lower-extras/029b-unequal-bases.md) is
on the right. The main new term 71000 p₁ comes from using these
private rays as replacements for their mates. The proof uses
reflection in a plane depending on the winner. It requires no
enumeration of graphs or colourings.

## More precise inequalities

Use units of 10⁻⁷. Set A = 155524, B = 26240, R = 71000 and

    V(m) = A min(m,2) + B (m−2)₊.

At a centre define U by the table for m+a+b < 4, and by
U = (m+a+b)A for m+a+b ≥ 4. Set U⁺ = U except at type 10 with
m = 0, where U⁺ = U + R/2.

| Type | m = 0 | m = 1 | m = 2 | m = 3 |
|---|---:|---:|---:|---:|
| 00 | 0 | 234938 | 469875 | 562925 |
| 10 | A | 382500 | 545985 | |
| 11 | 2A | 535000 | | |
| 20 | 2A | 3A | | |
| 21 | 3A | | | |

We will prove

    10⁷ ≤ Σ_private V(m) − R p₁ + Σ_centres U⁺.                         (2)

To obtain (1), maximise U⁺−Am over m. In type order 00, 10, 11,
20, 21, 22 the results are

    158827, 234937, 379476, 311048, 466572, 622096.

Subtracting these from (a+b)A + 2(2−a)·39710 gives 13, 7, 10992,
0, 0, 0. Use Σ m = 2E, Σ(a+b) = 2W and Σ(a−b) = D.

### When only the graph of bases is known

Assume in addition **ray criticality**. Deleting any one ray and the
constraints involving it leaves a colouring. Then every private ray
has m ≥ 1, since for m = 0 after deleting the ray it can always be
restored by looking at its two mates. Also a type 10 centre x cannot
have m = 0. Its bases are {x,v,y} and {x,s,t} with v,s,t private.
Delete v and colour. If x or y has value 1, restore v as 0. Otherwise
set x to 1 and v,s,t to 0. No other base is affected and no extra
neighbour of x is present.

Let p = n−w be the number of private rays. For any 0 ≤ r ≤ R and
h = A+r the private cost in (2) is at most hm−2r per ray, and the
centre cost is at most hm + Kᵢⱼ, where

    K₀₀ = 469875−2h,   K₁₀ = max(382500−h,545985−2h),
    K₁₁ = max(311048,535000−h),   K₂₀ = 2A,   K₂₁ = 3A,   K₂₂ = 4A.

Hence

    10⁷ ≤ 2h E − 2r p + Σ Kᵢⱼ cᵢⱼ.                                     (3)

It suffices to check r = 0, 7961, 68428, 71000 since the right side
is linear between these points. For example at r = 71000 we have

    10⁷ ≤ 453048 E − 142000 p + 16827 c₀₀ + 155976 c₁₀
                         + 311048(c₁₁+c₂₀) + 466572 c₂₁ + 622096 c₂₂.

Without criticality, add 2r per private ray with m = 0 and
[A+R/2−K₁₀]₊ per type 10 centre with m = 0 to the right of (3).

Here is the effect of (3) on the integer lower bound for E from
029b. The census uses the [graph generator](../flat-data/check.py)
and compares these two inequalities alone. A pattern can have
stronger separate bounds or fail other tests.

| Rays | Bases | Patterns | Min before | Min after | Same | Gain 1 | Gain 2 | Gain 3 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 11 | 7 | 28 | 28 | 7 | 0 | 0 | 0 |
| 29 | 12 | 53 | 23 | 23 | 49 | 4 | 0 | 0 |
| 29 | 13 | 426 | 17 | **18** | 221 | 201 | 4 | 0 |
| 29 | 14 | 3480 | 10 | **12** | 142 | 2424 | 911 | 3 |
| 30 | 11 | 4 | 30 | 30 | 4 | 0 | 0 | 0 |
| 30 | 12 | 28 | 25 | 25 | 24 | 4 | 0 | 0 |
| 30 | 13 | 218 | 19 | **20** | 91 | 120 | 7 | 0 |
| 30 | 14 | 1913 | 12 | **14** | 102 | 1195 | 614 | 2 |

## 1. Simultaneous replacements

Use a uniform random unit direction u and strength |u·x| for a unit
representative of x. Ignore the null set of ties. Call the strongest
ray in a base its winner. Blockers of x are its extra neighbours
and, when x is a centre, all its centre mates. Let Pₓ be the mass
in our units of the event that x wins some base and a blocker beats
it. Call this the raw event at x.

By [011](../twelve-bases/011-bowtie-bound.md), Pₓ ≤ V(m) at private
rays. More generally V(k) bounds the mass of winning a specified
base and losing to any of k fixed perpendicular rays. At a centre,
Pₓ ≤ U. For m+a+b ≥ 4 and type 00 use the circle bounds of
[013](../flat/013-flat-pair-budget.md), with the sharper single
blocker bound there and direct evaluation of the constants. For
a = 2 or type 10 with m = 2 use 029b. For m = 0 each centre mate
can beat x only when x wins its other base, costing at most A. The
remaining two bounds with m = 1 are checked in §5.

A private ray v is available as a replacement if m = 0, or if m = 1
and its sole extra neighbour z satisfies

    |u·z| < min(1/√3, |u·v|).                                         (4)

No such z is an original winner, and two available rays cannot be
extra neighbours since each would need to beat the other.

Whenever the raw event at x holds, x wins **exactly one** base and
that base contains another available private ray, replace x by one
such ray in the base. Make these replacements simultaneously. They
are the winners of a single ordering obtained by putting the chosen
replacements first. Indeed each belongs to one base only.

By [044](../winner-contact/044-simultaneous-winners.md), for any
order two disjoint bases must have perpendicular winners. To recall
why, process winners weakest first, selecting one unless a selected
ray blocks it. If a base remains unhit, its winner y was blocked by
a weaker winner x of some base containing no y. The unhit base cannot
contain x. A common ray of the two bases would put y in the base of x
by uniqueness of the common perpendicular. Thus these bases are
disjoint.

No perpendicular pair of winners in disjoint bases can use a
replacement. An extra neighbour cannot win by (4) and simultaneous
availability. A pair within a required base would require both rays
to be centres. So the two winners are original winners and the
weaker still has its raw event. If Pₓ* denotes the mass of the
**unreplaced** raw event, we have

    10⁷ ≤ Σₓ Pₓ*.                                                       (5)

## 2. Reflection

Fix a private ray v with m = 1 in a base {x,v,w}. Let θ ∈ [0,π/4]
be the angle from its extra neighbour z to the nearer of x,w.
By the single blocker formula of 011, with
f(t) = 2 asin(sin(t/2)/√2)/π, we have

    L(θ) = Pᵥ = 10⁷ ( f(θ) + f(π/2−θ) − f(π/2) ).
    dᵥ = A − L(θ) ≥ 0.

Call v good if dᵥ < R. On a raw event of x winning this base, put
a = |u·x|, b = |u·v|, c = |u·w|. Then a ≥ b,c and a ≤ 1/√2 since
a perpendicular blocker beats x. Reflect u across the plane
perpendicular to x. All wins of x and comparisons with its blockers
are unchanged. The smaller of the two projections in absolute value
on z is either |a cos θ−c sin θ| or |a sin θ−c cos θ|. Both are at
most

    M = a cos θ − c sin θ,

using a ≥ c and θ ≤ π/4. Call a direction bad if
M ≥ min(1/√3,b). Outside the bad part, at least one of the two
directions makes v available.

Let J(θ) be the largest mass, over any one perpendicular blocker of
x, of the event that x wins {x,v,w}, that blocker beats x and the
direction is bad. Let J₀(θ) be the mass of bad directions where x
wins that base and a ≤ 1/√2. The angular estimates in §4 give

    J ≤ dᵥ + 25000                 always,
    J ≤ dᵥ + 400                   if v is good,
    J₀ ≤ 2dᵥ + 160000             if v is good.                        (6)

For private x, reflection and the union bound give

    Pₓ* ≤ (Pₓ + min(m J, J₀))/2.                                      (7)

For a centre x let B be the base containing v, C the other base,
and z_B,z_C the numbers of centre mates of x in B,C respectively.
At most V(m+z_B) of Pₓ can occur when x wins C. In B only m+z_C
blockers can beat x. Hence the saving from replacing x when it
wins B alone is at least

    [Pₓ − V(m+z_B) − (m+z_C)J]₊ / 2.                                  (8)

Here [t]₊ = max(t,0). Savings from the two possible unique wins are
disjoint. When subtracting one or two expressions (8) from Pₓ, we
can upper bound the result by substituting U throughout, since
s − Σ [s−bᵢ]₊/2 is nondecreasing for at most two terms.

## 3. Paying for the private rays

First consider any base with at least two private rays. We claim its
private rays together cost at most Σ V(m) minus R per private m = 1.

* For any two m = 1 private rays x,v in the base, if neither is
  good, use their raw bounds A−R. If one is good, (7) twice and (6)
  give Pₓ* + Pᵥ* ≤ (Lₓ+Jₓ+Lᵥ+Jᵥ)/2 ≤ A+12700 ≤ 2(A−R).
  If all three are private with m = 1, sum the three pair bounds
  and divide by two.
* Suppose only v is private with m = 1. It suffices to treat a good
  v. Take another private ray x. If x has m = 0 it is always available
  and Pᵥ* = 0. Otherwise x has m ≥ 2. Since
  V(m) ≥ 2A ≥ 2R + 160000, equations (6) and (7) give
  Pₓ* ≤ V(m) − R + dᵥ. This pays for v since Pᵥ* ≤ A−dᵥ.

All other private costs here use V(m).

Now suppose v is the only private ray in its base B. Only good v
with m = 1 needs a saving. Request (R−dᵥ)/2 from **each** centre
mate x. In (8), z_B = 1 and x has type 10, 11 or 21. The needed
inequality after substituting U is

    U − V(m+1) − (m+z_C)(dᵥ+400) ≥ R−dᵥ.                              (9)

At type 10 with m = 0 simply use the extra R/2 in U⁺ instead.
For all other cases check (9) at dᵥ = 0,R with m ≤ 3−z_C. For
example at type 10 and m = 1 it reduces to
382500−311048−400 ≥ 71000. For larger m the left side increases
by at least A−B−R−400 > 0 per step. This completes the transfers
and proves (2) by (5).

## 4. Checking the reflection estimates

Keep the notation of §2. Use folded azimuth t ∈ [0,π/2] so that

    b = √(1−a²) cos t,    c = √(1−a²) sin t.

The joint density in a,t is 2/π. A blocker with unsigned azimuth β
can beat x on only one of the two relative sign choices since the
smaller projection is at most max(b,c). Write H(s) = s/√(1+s²).
The conditions on a from winning and being beaten are

    F(t) = max(H(cos t),H(sin t)) ≤ a ≤ H(cos(t−β)) = Tβ(t).

Being bad is another lower bound a ≥ K(t). Put
q = cos θ, s = sin θ sin t, h = q²+s². Solving M ≥ 1/√3 or M ≥ b
gives

    K(t) = min( (q+s√(3h−1))/(√3 h), H((cos t+s)/q) ).
    J = (10⁷/π) max_β ∫₀^{π/2} [ Tβ(t) − max(F(t),K(t)) ]₊ dt.

For J₀ use the constant upper limit 1/√2 and double the prefactor.

On each half of the interval F is concave. So is K on the whole
interval. The second branch follows by increasing concave
composition. For the first, the map

    a ↦ (q a−1/√3)/√(1−a²)

is increasing and convex from 1/(√3 q) to 1. Its second derivative
has numerator 3q a−(1+2a²)/√3, a concave quadratic nonnegative at
both endpoints. The inverse is increasing concave, composed here
with s. The minimum of the two branches is concave as well.

Use a grid of spacing δ = π/320 for both β and t. Tβ has curvature
at least −5/4 in either variable as in
[031e](../flat-continuation/031e-path-of-high-rays.md). Rounding β
to adjacent grid points preserving its mean costs at most 5δ²/32
pointwise by variance at most δ²/4, using convexity of the positive
part. For fixed grid β, bound separately on each cell by using F
alone or K alone, taking the smaller of the two upper integrals.
For either lower function, linear interpolation of the positive
parts at the endpoints underestimates by at most another 5δ²/32
pointwise by concavity of that lower function. The total correction
after integration and scaling is at most 10⁷·50/(32·320²). The
constant upper limit for J₀ needs neither correction.

L increases with θ by concavity of f, and J,J₀ decrease because M
does. Thus on a θ interval check the upper value of L at the right
endpoint against the upper values of J,J₀ at the left endpoint.
Use both good-ray bounds whenever that upper L exceeds A−R.
[backup.py](backup.py) verifies (6) with 65 intervals, smallest
width π/2048, using [directed arithmetic](../enclosures.py).

## 5. Two centre bounds

For types 10 and 11 with m = 1 use the [031e](../flat-continuation/031e-path-of-high-rays.md)
grid bound with N = 320. Around the centre the first mate frame
has angles 0,π/2 with 0 the fixed blocker. The other frame is
α,α+π/2 with α ∈ [0,π/4] by reflection. For type 11 either of its
two mates can be the second fixed blocker. The free extra neighbour
runs through all azimuths modulo π.

At azimuth t a mate or blocker at β gives height H(|cos(t−β)|).
The raw interval length is the positive part of the maximum
blocker height minus the minimum of the two frame heights, each
frame taking its maximum. The rounding correction from 031e is
unchanged when a fixed blocker rotates with the second frame.
At any point keep the active blocker branch and active frame when
rounding. The blocker term has the same curvature bound whether
rounded freely or by the rounding of α, and the frame term uses
the same integrated corner correction. No independence of these
two interpolations is needed. The trapezoid step π/(2N) hits every
frame corner after rounding. Including ceil(25000000/N²) = 245
units of correction gives 382256 for type 10, and 529457 or 534964
for type 11. These are below the entries in §1.

Run the following in this directory with standard Python 3.

    python3 -B backup.py
    python3 -B centres.py
    python3 -B counts.py

The third script checks the integer arithmetic and then generates
the comparison table. Only this last comparison uses base graphs.
