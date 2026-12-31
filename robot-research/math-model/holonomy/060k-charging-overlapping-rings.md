# Counting overlapping rings on the same loops

This answers the counting question in [notebook 43, §5](../../notebook/43-the-space-of-bases.md).
A direction has **90° to spend at all its crossings together**.
Many rings can use the same direction. Two can even use the
same crossing without using a common open arc. We can count each
little arc exactly, with no numerical angles in the test.

The test is strong enough to recover the following orders from
pentagon and heptagon charges on three examples.

| System | Distinct charges | Strict lower bound from their sum | Integer conclusion |
|---|---:|---:|---:|
| Conway–Kochen | 98 | 100897/3360 = 30.02886… | ≥ 31 |
| Peres | 45 | 519/16 = 32.4375 | ≥ 33 |
| [Cubic](../base-types/056c-a-rigid-cubic-example.md) | 126 | 601537/15980 = 37.64311… | ≥ 38 |

The Peres certificate works from perpendicularities alone and uses
only pentagons. For the other two the checker uses signs of dot
products and determinants. No turn need be declared shorter than
45°. In all three certificates the charge **covers each elementary
arc exactly once** after division by the common denominator.

These are tests of a possible proof method. The known systems
already have their rays explicitly listed. The open part is to
force enough charges from uncolourability. Even a colourable
configuration can have a large value. The inequality below applies
to every finite configuration of real rays in dimension three.

## 1. The counting theorem

Use the frame space of [060](060-frame-rings.md). At a pivot ray
v mark the frame of every perpendicular pair v,a on its 90° loop.
A pair of perpendicular neighbours gives the same mark. Between
two distinct marks named by a and b there are two arcs.

* A goes from a to b as lines. Its length is the acute angle
  between a and b.
* B is the complementary arc. It takes a to the slot perpendicular
  to both v and b.

Measure length in **quarter-turns**. A ring of m distinct rays
has consecutive perpendicularities cyclically. Use rings with
no three consecutive rays forming a basis. For each v on the
ring the neighbouring rays name two distinct marks. We allow
the following charges. Multiplicities are nonnegative integers.

| Name | What to use | Strict price in units of 1/40 quarter-turn |
|---|---|---:|
| A5 | A at all five pivots | 115 |
| A7 | A at all seven pivots | 114 |
| B5 | B at all five pivots | 80 |
| H5 | A at positions 0 and 2 of a pentagon | 40 |
| H7 | A at positions 0, 2 and 4 of a heptagon | 40 |

The starting position of an H charge is part of the choice.
Here we use A7 only when the product of the seven step-two dot
products is positive. [060d](060d-odd-rings.md) allows one to
drop this sign test. The restriction keeps the proof short.

Write A5 and so on also for counts with multiplicity. Suppose
that on **each** loop no open gap between successive marks is
used more than D times. For a nonempty collection, if h distinct
directions are used as charged pivots, then

    40 D h > 115 A5 + 114 A7 + 80 B5 + 40 (H5 + H7).              (1)

Indeed integrate the number of uses over the loops. Each loop
contributes at most D. Endpoints cost nothing. The price bounds
in §2 give the other side. One can replace D h by the sum of
the separate maximum loads at the pivots.

Thus to force **31 rays** it suffices to find charges with
right side at least 1200 D. With no assumption on signs one can
try the more demanding, graph-only version in §3. Every term in
(1) uses a proper arc of its pivot circle. In particular one
cannot get credit for going all the way round a single loop.

## 2. Why the prices are strict

For H5 take the path from ray 4 to ray 1 to ray 3. For H7 take
6 to 1 to 3 to 5. Each step is precisely the A length at the
skipped pivot. The endpoints are perpendicular. Equality at
90° would put the steps on one projective geodesic, since one
can lift consecutively to acute spherical steps. The first
two steps have different normals, the two distinct pivots.
Thus equality is impossible.

For A5 and A7 use the first argument of [060d](060d-odd-rings.md).
In a pentagon the product of the five step-two dot products is
always positive. Indeed we may take representatives

    e₁, e₂, (a,0,b), (−bc,−ad,ac), (0,c,d)

in order. The product is (abcd)². No factor vanishes. For A7
we took positivity as a hypothesis. Orient the unit rays rᵢ
so all step-two dot products are positive, possible since those
edges form one cycle. If αᵢ is the ith A angle in radians, the
unit vectors

    (−1)ⁱ (rᵢ₋₁−rᵢ)/√2

walk from a point to its antipode with steps
f(αᵢ) = acos((1+cos αᵢ)/2). Since f is concave, with derivative
cos(α/2)/√(1+cos²(α/2)), this gives

    (2/π) Σ αᵢ ≥ (2m/π) acos(2 cos(π/m)−1).

The right sides exceed 115/40 and 114/40 for m = 5 and 7.
The routine `prices` checks both comparisons by the alternating
cosine series using rational bounds on π.

For B5 the five B turns cycle all slots by [060c §1](060c-cycling-pentagons.md).
Their length exceeds 180° by [060b](060b-half-turn.md). Here
is also a proof using only pentagon angles. Put xᵢ = cos² αᵢ,
so B has length f(xᵢ) = asin √xᵢ in radians, using f now for
this new function. From the pentagon identity in 060c, put
t = x₀, a = 1−x₂ and b = 1−x₃. Then

    ab = t,        t < a,b < 1,
    L = Σ f(xᵢ) = f(t) + g(a) + g(b),
    g(a) = f(1−a) + f((a−t)/(1−t)).

Take a ≥ b. With A = √(1−a), B = √(1−b), differentiation gives

    a g′(a) / (b g′(b)) = √(b/a) (1+A)/(1+B).

The derivatives are positive. As a increases from √t towards 1
at fixed t, the ratio is below one after the starting point.
Thus L decreases strictly to f(t)+g(1)+g(t) = π. This proves
the strict B5 price even when some B turns exceed 45°.

## 3. Counting without the crossing order

Fix v. In its perpendicular plane take a generic pair of
perpendicular coordinate axes. Give each neighbour a bit according
to the sign of the product of its two coordinates. This is
well-defined on lines. Perpendicular neighbours have opposite
bits. On the loop of v the coordinate frame is a test point.

**An A arc contains the test point precisely when its two
neighbours have different bits.** Indeed as a line turns from
one neighbour to the other through their acute angle, its bit
changes each time it crosses a coordinate axis. There is at most
one crossing. B therefore charges equal bits.

To check the load at v without geometry, take **all** bit
assignments on its neighbours that split each perpendicular pair.
Count A and H when the bits differ and B when they agree.
If every assignment has total at most D, this holds on every
open gap in every realization. Unknown extra perpendicularities
can only decrease the number of assignments. As usual the rings
used in the test must have distinct consecutive edge frames.

For Peres the 45 entries below pass this stronger test. With
one bit fixed to remove global complementation there are 132
local assignments across the 33 pivots. Of these 114 have load
four, two have load two, and sixteen have load zero. The data
even restrict possible local orders since a low-load assignment
can occupy only a limited total angular length.

## 4. Using signs for a sharper test

If the signs are available use a representative of v to orient
its loop. Write

    s(a,b) = sign(det(v,a,b) (a·b)).

This is the sign of sin(2φ) for the angle φ from a to b
about v. It tells which way the A arc goes. It is zero exactly
at coinciding marks, including perpendicular companions.

Count a gap by the mark c immediately before it in positive order.
If c names the first endpoint a, the gap lies in A when s(a,b)
is positive. If c names the last endpoint b it lies in A when
s(a,b) is negative. At any other mark the test for A is

    s(a,c) = s(c,b).

To see this, on the circle of lines of length 180° take a at
0° and b at an angle between 0° and 90°, reflecting if needed.
When c is strictly between them both signs are positive.
Replacing c by its perpendicular reverses both. On the other
open arc the signs differ.

This gives a test at every elementary gap using only signs.
It also works on partial data by trying all allowed local cuts
or orders at the pivots where signs are unavailable. For A7
one still needs the product condition or the negative-product
argument of 060d.

## 5. Certificates and a search for them

Run `python3 -B arc_cover.py` with assertions enabled in this
directory. The [checker](arc_cover.py) uses the exact arithmetic
and orderings of rays from [060c](pentagons.py). Each file starts
with the example and denominator D. A row is a multiplicity, the
letter A, B or H, and the ring in cyclic order, indexed from zero.
Different charges can use the same underlying polygon.

| Data | D | A5 | A7 | B5 | H5 | H7 | Gaps |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Conway–Kochen](arcs-ck31.txt) | 336 | 924 | 792 | 368 | 3320 | 1120 | 91 |
| [Peres](arcs-peres33.txt) | 4 | 34 | 0 | 0 | 32 | 0 | 96 |
| [Cubic](arcs-cubic.txt) | 2397 | 8742 | 1578 | 12912 | 24945 | 9831 | 126 |

To find such data, give each permitted charge a nonnegative
variable and maximize the right side of (1). Bound each arc
load by one, using one constraint per elementary gap or per
local bit assignment. Clear denominators in a rational solution.
The verification above does not rely on optimality or on the
solver. At the opposite end, any nonnegative lengths on gaps
or masses on local cuts satisfying the charge inequalities give
an upper bound on this optimization by summation.

A useful check on near equality is the following. In quarter-turns,
the sum over all gaps of length times (1−load/D), **plus** the
sum of all strict excesses of the charges over their tabulated
prices divided by D, is exactly h minus the right side of (1)
divided by 40 D. Here include only circles used in h. For
instance the Peres certificate leaves 9/16 of a turn in total.
Any realization supporting the same data on those 33 pivots
can spend less than 9/16 on zero-load gaps. This is a joint
restriction even when the order is unknown.

The main missing lemma is one about KS systems. We would need
a lower bound on the optimum, possibly after adding other kinds
of charges. The count of disjoint rings in [060g](060g-shortest-packing.md)
does not supply it. The gain here is that even the two or three
alternating turns of an odd ring can be charged, while the
remaining turns are available for other uses.
