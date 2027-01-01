# Two holes with seventy perpendicular pairs

**Theorem, using computer-assisted integrals.** Suppose each of
30 distinct real rays in dimension three belongs to a geometric
basis of the set. If there are at most **70 perpendicular pairs**,
deleting at most two rays makes the entire perpendicularity graph
properly three-colourable.

At 70 the mean number of holes in the construction below is at most
**2.999722128740**. By [062h](062h-sixty-nine-pairs.md) we need
only treat this edge count. A covered example needing three holes
at order 30 would have **71 to 75** perpendicular pairs, by
[104d](../projective-incidences/104d-seventy-five-on-thirty.md).
This is a result about proper labelling after deletions. A KS
colouring still requires a separate argument.

The gain comes chiefly from changing a ray to a label **missing
among all its neighbours**. The angle to check for simultaneous
changes is less than 19°. We also count distinct neighbours of
degree-six rays. The original restoration integral is unchanged.
Section 6 quantifies what its refinement alone can achieve.

## 1. The rule for changing a label

Take the uniform orthogonal frame of
[062d §§1–3](062d-two-holes-through-twenty-nine.md). Label by
largest absolute coordinate. Of the two ends of each conflict
(same label on perpendicular rays), erase the one with higher
score, the sum of its other absolute coordinates divided by its
largest. Ignore ties of probability zero. All tests below use the
original labels and scores.

Use the restorations counted in 062h. Each restores an erased ray
to its original label. It has just one conflict neighbour, which
was also erased and has at least two conflicts. At the ray x being
restored, sign and permute the frame so that

    x = (p,q,1),     0 < p < q < 1,      R² = 1+p²+q².

Its unique conflict neighbour then has form

    y = (−u,−v,1),      pu+qv = 1,      0 < u,v < 1,

and the counted event requires **u > v**. Use just these events.

Here is a second, simultaneous operation on erased rays. Require
p < 0.46 and q > 0.97. In the projective circle of x's neighbours
move along the arc of label 3 in order of increasing u, starting
at u₀ = (1−q)/p. Write y for the first neighbour on this arc.
Require y to beat x and **u < v**. Thus x cannot already be
counted by the restoration above.

Just before the arc of label 3 comes the entire arc of label 2.
Indeed its representatives are

    (a,−1,q−pa),       −u₀ ≤ a ≤ 1.

They go from a = 1 down to a = −u₀. Write L₂ for the length of
this arc, and ℓ for the distance from the start of label 3 to y.
Let A be the gap immediately preceding y, and G the gap immediately
following y. If

    A > L₂ + ℓ,                G ≥ 19°,

change x to label 2, removing its erasure. The first inequality
ensures no neighbour initially has label 2.

**The changes work together.** Only a perpendicular pair with
the same new label could cause trouble. Keep the coordinates at x.
A second changed ray z going from label 1 to 2 has absolute
coordinates (1,t,w) with t > 0.97 and w < 0.46. Its middle
product with x dominates, since 0.97² > 2·0.46.

If z goes from label 3 to 2, write z = (−w,−t,1), with the same
bounds. Now pw = 1−qt < 0.06. The distance from the start of
label 3 to z has tangent

    (w−u₀)R / [q(1+w u₀+t)]
        ≤ √(2·0.46²+0.06²)/(0.97·1.97) < tan 19°.

The arc is acute by the positive denominator. By the following
gap condition z must be y. Exchanging x and z, each must beat
the other. This proves the assertion. It also shows why the
following gap matters even when the preceding gap suffices to
free the new label.

## 2. A two-dimensional integral

Work in **millionths** for probabilities and expectations. For
fixed p,q in the box above restrict to p+q > 1 and put

    U = min(1/(p+q), (q(p+q)−1)/(q−p)).

The tests u < v and u+v < p+q hold for u₀ < u < U.
Discard U ≤ u₀. Put V = (1−pU)/q. By cross products,

    tan L₂ = (1+u₀) R / (1−u₀+q−p),
    tan L₃ = (U−u₀) R / [q(1+U u₀+V)],

where L₃ is the length of this initial segment of the conflict arc.
Both angles are acute. For a gap of length A define

    C(A) = 10⁶ ∫ 12/(πR³) · min((A−L₂)₊, L₃)/180° dp dq.          (1)

For now ignore G. The uniform spin about x puts the end of the gap
in the desired arc with precisely the conditional fraction used
in (1). The arc of label 2 and the initial arc up to y fit inside
the preceding gap, so y really is the first conflict. Other gaps
at x cannot claim this same change. The two choices of orientation
on the circle are equiprobable by frame reflection. Thus **each end
of the gap** can be credited C(A)/2, conditional on its own check
of G as a fixed angular gap.

For every pair of gaps in a half circle of length 90° we have

    C(A) + C(90°−A) ≥ 310.                                       (2)

The integer certificate gives 310.146. Cap each endpoint credit
at 155. The total is still at least 310, since each gap has two
equal credits before checking G.

[relabel.cpp](relabel.cpp) uses rectangles of widths 2⁻¹² and
2⁻¹⁶ in p,q inside the specified box. It uses only cells passing
p+q > 1 and q(p+q) > 1 throughout. Uppercase P,Q are upper
endpoints, lowercase p,q lower endpoints. Use an upper bound
on u₀ and a **lower** bound on U from

    (1−q)/p,      min(1/(P+Q), (q(p+q)−1)/(Q−p))

respectively, rounding outwards with unit 2⁻²². For L₃ we may stop
at this shorter endpoint, since the angle increases with u. Use an
upper bound on v there and on the denominator of its tangent.
Bound L₂ upwards and L₃ downwards in units of 1/256° with the
integer arctangent estimates of 062d §6. The density in millionths
is bounded below by rounding down 3819718 divided by the cube
of an upper bound on R.

Each cell contributes a ramp of this lower slope from the rounded
start for the rounded length. Summing slopes gives all grid values.
The lower sum plus its reflection is linear on each grid interval,
so testing the endpoints suffices. The least sum occurs at 45°.
With fewer than four million cells, slopes below four million and
23,040 steps the accumulators fit in signed 64 bits. Intermediate
products for density and angle conversion use signed 128 bits.

## 3. Paying for exceptions and short gaps

Use [062h §§1–2](062h-sixty-nine-pairs.md#1-the-first-mean-and-the-exceptional-ray).
At each ray fix a basis through it. Its mates divide the neighbour
circle into two halves. There are 60 halves and 140 gaps. The same
line on the two- and three-gap allowances gives a first mean at most

    40·48044.674420 + 20·54845.757597 = 3018702.128740.

A half with one, four, or at least five gaps saves at least 16155,
3776 or 8558 respectively, by the concavity test in 062h. A ray
having any such half is exceptional. On all other rays call the
gaps of two-gap halves long and of three-gap halves short.

We claim that simultaneously we can take

* 310 per nonexceptional two-gap half, and
* the **unchanged** lower bound (1) of 062h on each nonexceptional
  three-gap half.

As in 062h, only count old restorations with both ends
nonexceptional. Each comparison between a long A and a short B
uses a value v(B) ≤ 280, covered by its restoration event plus
one quarter of the tangent slack of A. Count the new label changes
only at long gaps. Here is the full adjustment to the accounting.

1. If a long gap is below 19°, the slack of its entire half is
   at least 10411, by using 19° and 71°. Discard both the changes
   and the comparisons coming from this half. Its slack pays the
   310 and at most eight lost comparisons at 280 each. At each of
   its two outer ends also pay up to 155 + 2·280 = 715 for losses
   from the adjacent half. This still uses at most 3980. No other
   use of the slack of this discarded half is needed.
2. On any remaining long gap, the only unpaid losses are next
   to short gaps. A short gap t can meet a long gap at at most
   one end. For t < 19° reserve 155 for a possible lost change
   on that long gap. For t < 10° reserve an additional 560 for
   the two possible lost comparisons there, because of the old
   10° test. These reservations use the slack of t.
3. In the discrete check of 062h §2 subtract these reservations
   on the corresponding sixteenth-degree bins before minimising.
   Even making the deductions at internal short gaps, the remaining
   slack is nonnegative. The lower bounds after subtracting
   276(b+c) for ends 00,01,02,11,12,22 are still respectively
   **0,175,277,420,556,714**. This proves the claim.

Thus the savings for changes, the old restorations and unequal
spacing are all compatible. In particular no condition on the
smallest angle in the original problem is needed.

## 4. Counting the slots

Write nⱼ for the number of halves having j gaps. Then

    n₂ = 40 − 2n₁ + Σ_{j≥4} (j−3)nⱼ.

Discard at most one two-gap half per exceptional vertex. Two
one-gap halves save enough by themselves. With one such half
at least 37 nonexceptional two-gap halves remain, also sufficient.
Otherwise there are at least 40. Two four-gap halves or one
half with at least five gaps now suffice, using §3.

There is at most one exceptional ray, of degree e = 6 or 7.
Put e = 0 if absent. Let p,h count nonexceptional vertices of
degrees five and six. Put

    p+2h = 20 − (e−4)[e ≠ 0],              k = p+h+[e ≠ 0].

As in 062h §3, the k rays of degree greater than four contain
at most U₀(k) = floor((11k² + 469k − 250)/312) edges. Use the
same slot numbers there. Of the edges from nonexceptional
degrees five and six to degree four at least

    M = max(0, 4p+6h−2U₀(k))

have a slot numbered zero or one at the higher end. Among these
edges the number with a zero at that end is at least

    Z = max(0, M−2p, 6h−binom(h,2)−k).

The new term follows by taking the union of the neighbourhoods
of the h rays. Each contributes six rays, and any two have at most
one common neighbour. At most k distinct neighbours are in the
higher-degree set. Every neighbour outside it gives an edge
counted at a zero slot of a degree-six ray.

By 062h §3 each of the M edges earns at least 140 above the basic
410p allowance, and each zero at least a further 412. These are
separate lower bounds on the two counts, even when Z > M. The
resulting gain in addition to the 40·310 is

    410p + 140M + 412Z + 3776[e ≠ 0] − 276 min(e,p).

Minimising over h gives 6580, 7320, 6914 for e = 0,6,7. In each
case the minimum occurs at h = 3. Consequently the final mean is
at most

    3018702.128740 − 12400 − 6580 = 2999722.128740

millionths. Since the number of holes is integral, some frame gives
at most two. This proves the theorem.

## 5. Reproduction

From this directory use Python 3 and a C++20 compiler supporting
signed 128-bit integers, with assertions enabled.

~~~bash
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
python3 -B change_label.py
~~~

[change_label.py](change_label.py) checks (2), the two upper
bounds in §6, and the counts in §§3–4. It repeats the earlier
integrals and calls [extra_pairs.py](extra_pairs.py) with the
reservations. Its default without reservations still checks 062h.

## 6. How much can refining the original boxes gain?

For the restricted event integrated in
[restore_leaf.cpp](restore_leaf.cpp), here are bounds in millionths.

| A | B | Original lower | Upper even with exact integration on that domain |
|---:|---:|---:|---:|
| 45° | 15° | 339.808 | 367.408 |
| 45° | 30° | 298.063 | 325.230 |

[restore_upper.cpp](restore_upper.cpp) uses an outer sum with
mesh 1/1024 in the original ranges of p,q,u. For the tests of
[062d §7](062d-two-holes-through-twenty-nine.md#7-certifying-the-restoration-integral)
discard a box only when a necessary inequality fails throughout.
For example bound the positive factor qu−pv from above in D,
since q > p and u > v in this event. Use the upper bound
0.303963551 for 3/π². The same rational trigonometric enclosures
as for the lower sum suffice.

Thus a probability near 688 millionths at 45° and 15° would
require a different event or convention. Also, the worst case
for the slot count need never use a 15° gap. For instance in
the counting relaxation take 20 degree-five rays and 10
degree-four rays with gaps exactly 30° or 45°. Pair the 40
slots numbered one among themselves, likewise the 40 zeros.
Pair the 20 twos at degree five with twos at degree four and
pair the remaining twos there. The high set has 40 edges,
within the bound. There are just 40 long-to-short comparisons,
two for each 1,1 edge. Even the upper bound gives only
40·325.230 = 13009.2, short of 18702.128740. This is a formal
slot assignment to test the method. No geometric realisation is
asserted. Refining only the restoration boxes therefore cannot
prove the theorem by the count of 062h.
