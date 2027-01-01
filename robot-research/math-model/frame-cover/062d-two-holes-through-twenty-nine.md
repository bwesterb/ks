# Two deletions through 29 rays

**Shorter proof now available.** [104b §5](../projective-incidences/104b-triangles-and-quadrilaterals.md)
uses the first average alone and removes the restriction on the
cover at 29. [104c](../projective-incidences/104c-seventy-two-by-pentagons.md)
improves the pair count again.

A proper three-colouring assigns one of three labels to each
ray so that perpendicular rays have distinct labels. A hole
is a ray we leave unlabelled. Use the full orthogonality graph
of distinct real rays in dimension three. Write d(x) for degree
and m for the number of perpendicular pairs.

**Theorem, computer-assisted constants.** At most two holes
suffice for a proper three-colouring in either of these cases.

1. At most 28 rays, with no further hypothesis.
2. 29 rays covered by bases, provided one can choose a cover
   without using a basis whose three degrees are all six.

**KS consequence.** Every ray-critical KS system through 29
has such a labelling. Indeed every ray lies in a basis and
[047f](../interior/047f-fourteen-interiors.md) bounds each
basis degree sum by 17 or less. The result also applies to
any KS family through 29 after discarding rays outside bases.

In a KS family each label class misses some basis, so the
sum of the original basis multiplicities at the holes is at
least three. In particular with multiplicities at most two
there are **exactly two holes**, at least one of them shared.
The six cases and hole moves of
[049zzp](../fields/049zzp-two-omitted-rays.md) now apply
unconditionally in this flat setting through 29. This gives
a description to work from, leaving open how to find a KS
colouring or prove a lower bound of 31.

The proof uses the pair limit of
[104](../projective-incidences/104-seventy-four-right-angles.md)
and integrates around just one ray and one perpendicular pair.
No candidate systems are enumerated. The average number of
holes for 29 is at most **2.999745778024**. A local restoration
in §3 makes the difference at the last edge count.

## 1. Choosing and comparing labels

Use a uniformly random orthogonal frame. Ignore ties of
probability zero. Give x the tentative label of its largest
absolute coordinate. For this label let the **score** be the
sum of the other two absolute coordinates divided by the
largest. Smaller scores have priority. Erase x if any
perpendicular neighbour with the same label has smaller
score. The surviving labelling is proper. Erasures are based
on the original tentative labelling throughout.

To see the geometry, use signs and permutations to put

    x = (p,q,1),     0 < p < q < 1,      R = √(1+p²+q²).

These coordinates have density 12/(πR³) in dp dq. The
spherical area element in this chart is dp dq/R³ and the
48 signed permutations give equal sectors. Conditional on x
the spin around it is uniform. Its neighbours are fixed
relative to one another on a projective circle in x⊥ of
circumference 180°. Each neighbour with the same label must
have the form

    y = (−u,−v,1),     pu+qv = 1,     0 < u,v < 1.

Indeed both terms must oppose the third coordinate in the
inner product. These y form an arc, increasing u from
u₀ = (1−q)/p to 1, with v falling from 1 to v₁ = (1−p)/q.
Use the empty arc if p+q ≤ 1. Since u+v increases with u,
the neighbours erasing x occupy an initial segment of the arc.

Let L be the length of this segment in degrees. For every gap
of size a between consecutive neighbours in the full circle
define

    Q(a) = E min(a,L)/180.

The probability of erasing x is exactly the sum of Q(a) over
the gaps. For fixed p,q put the start of the segment uniformly
on the circle. In each gap it reaches the next neighbour from
a set of starts of length min(a,L). This argument accounts
for all overlaps.

## 2. First average

Use the nondecreasing concave upper bound U for Q certified
in §6. Extend it constantly above 90° since the arc lies
between acute endpoints. Its values at multiples of 1/16°
are computed to within two trillionths. Below, upper endpoints
are used for positive coefficients, lower endpoints for negative
coefficients.

For d neighbours the loss probability is at most d U(180°/d)
by Jensen. This bound is concave in d by the perspective
inequality, setting its value to zero at zero. At 28 rays
we have m ≤ 71 by 104. Use the affine upper bound on integer
degrees through d = 5,6. The expected number of holes is at most

    28·5U(36°) + 2·[6U(30°)−5U(36°)] ≤ 2.955610900498.

The first assertion follows. Smaller sets can be padded to 28.

Now suppose the 29 rays are covered as in the theorem.
Fix such a cover and write r(x) for the number of its bases
through x. For each of these bases separately the two mates
of x split its circle into two halves of length 90°. A half
having k gaps costs at most G(k) = k U(90°/k). Again G is
concave. Use these two rounded upper bounds and their
affine interpolation, taking the decimals as exact.

    G(2) ≤ g₂ = 0.048044674420,     G(3) ≤ g₃ = 0.054845757597,
    B(d) = (6−d)g₂ + (d−4)g₃.

Write C(x) for the sum of U on the gaps around x. When
both halves have two or three gaps, C(x) ≤ B(d(x)) by
the half-circle bounds. For other splits §4 checks the
slack directly against this same rounded B. At m = 74
the sum of B alone can exceed three.

## 3. Restoring leaves

In the graph of tentative conflicts, join perpendicular rays
with the same tentative label. Restore every erased x that
has just **one** conflict neighbour y, if y was also erased.
Indeed y beats x and is beaten by another neighbour z, so
y has at least two conflict neighbours and stays erased.
Consequently all these restorations work simultaneously.

Count just restorations in which xy is in a cover basis. This
basis is unique. For a fixed ordered pair x,y use the following
four combinations of gaps.

* On the circle of x, take one of the two gaps a adjacent to y.
* On the circle of y, take one of the two gaps b adjacent to x,
  with z at the other end.

For now require all gaps at x to be at least 10°. In the
coordinates of §1 require x to lose to y, with u > v.
Require the distance from y to the start u₀ of the full
same-label arc to be less than a and the distance to the
other end less than 10°. Use the a gap towards u₀. This
makes y the only conflict at x. Finally require the b gap
to go from x towards x × y, with z beating y. Here x,y
are oriented as displayed in §1.

Conditional on the images of the two unoriented perpendicular
rays, each combination gets a factor 1/4. The three signs of
the images of representatives of x,y and their normal are
independently uniform. The two choices of direction on the
two circles are the signs of the normal relative to y and
to x. Thus the four events are disjoint, including when
some gap sizes coincide. Restorations of x at other edges
are disjoint because y is its unique conflict.

Write F(a,b) for the probability of this particular event,
including the factor 1/4. Section 7 gives lower bounds on
eighth-degree boxes. For example throughout 45° ≤ a ≤ 45⅛°
and 30° ≤ b ≤ 30⅛° the bound is 0.000298063.
Only a subset of the four combinations will be needed.

## 4. A lower bound at each basis

Put K = 0.000140. For each cover basis A let J(A) be the
expected number of restorations counted at its ordered
edges. We claim

    J(A) + Σ_{x∈A} [B(d(x))−C(x)]/r(x)
        ≥ K Σ_{x∈A} (d(x)−4)/r(x).                              (1)

Here are the local tests. For h equal to 45° or 30° let

    Sₕ(t) = U(h) + U′₊(h)(t−h) − U(t).

This slack is convex and nonnegative. It decreases towards
its minimum zero at h from either side. For a half with
two gaps use h = 45°, for three use 30°. The slacks sum
to exactly G(k) minus the U costs of the half.

Call a ray regular at A if both halves have two or three
gaps and no gap is below 10°. For an irregular ray the
checker gives

    B(d) − C ≥ K [d−4 + 4⌊d/2⌋].                                (2)

Use the G bounds on both halves. For k > 4 use the line
through G(3),G(4). If the only issue is a gap below 10°,
use also Sₕ(10°) and the slack of the remaining k−1 gaps
with average at least 80°/(k−1), by Jensen. Check degrees
2 to 28 and all splits of d. Since r ≤ ⌊d/2⌋, after paying
its own term in (1) an irregular ray has at least 4K left
to cover both other terms if regular. This proves (1)
whenever any ray is irregular.

Suppose all three are regular. At x there are 6−d(x)
halves with two gaps, and d(x)−4 with three. For every
ordered pair x,y in A and every choice of a two-gap half
at x and three-gap half at y, count the restoration in §3
with the gaps on those halves. Put

    l = 6−d(x),      m′ = d(y)−4.

There are l m′ combinations, each with a gap a next to y
and a gap b next to x. Give each combination at least

    F(a,b) + S₄₅(a)/(r(x)m′)
           + [S₃₀(b) + E·2S₃₀((90°−b)/2)]/(r(y)l),              (3)

where E = 1 if the third ray has degree six, and zero
otherwise. These payments use the available slack only
once. The end gap a is used for m′ opposite halves, and b
for l. The other end gap of each half is distinct. At E = 1
the third ray has no two-gap half, so the two remaining
gaps on this three-gap half are unused. Jensen gives the
bonus shown.

Minimise (3) on bins of width 1/8°, with 10° ≤ a ≤ 80°
and 10° ≤ b ≤ 70°. Add these minima for the six ordered
pairs, allowing all 1 ≤ r(x) ≤ ⌊d(x)/2⌋ independently.
Here are lower bounds on the resulting sum divided by
the sum multiplying K on the right of (1). The degree
triple 444 has zero demand and 666 is excluded.

| Degrees | Lower bound in millionths |
|---|---:|
| 445 | 495 |
| 446 | 481 |
| 455 | 411 |
| 456 | 364 |
| 466 | 279 |
| 555 | 326 |
| 556 | 254 |
| 566 | 147 |

For each slack on a bin take the endpoint nearest h,
or zero if the bin contains h. At a grid point above h
a lower bound on the derivative is the secant to the
next point after h. Below h use the upper bound from
the preceding point. This accounts for all intermediate
angles without any numerical assumption on their spacing.
This proves (1).

## 5. Summing over the cover

Each ray occurs r(x) times. Subtract the restorations from
the initial expected cost. By (1) the expected number left
unlabelled is at most

    Σₓ [B(d(x))−K(d(x)−4)].

The slope is positive and m ≤ 74. Thus with 29 rays the
last expression is at most

    26 g₂ + 32 g₃ − 32 K ≤ 2.999745778024.

This proves the second assertion. The estimates also show
that a random frame succeeds with probability at least
(3−2.999745778024)/3. For an uncolourable flat family with
all rays covered, fewer than two holes is impossible and
the lower probability bound improves to 3−2.999745778024.

## 6. Certifying the single-ray integral

Use radians in the calculus here. Put H(p,q) = p²−(1+p)(1−q).
The initial segment in §1 is nonempty exactly when H(p,q)>0,
by evaluating u+v at u₀. It ends at the earlier of 1 and
u⁎ = [q(p+q)−1]/(q−p). At u⁎ the scores are equal. The
full arc is used when H(q,p) ≥ 0.

The angle to a point u starting from u₀ has tangent

    (u−u₀) R / [q(1+u u₀+v)].

Consequently its endpoint angle is arg(D+iN), with

| Endpoint | D | N |
|:---|:---|:---|
| 1 | p(1−p)+q(1−q)+pq | (p+q−1)R |
| u⁎ | p(q−p)+p(1−p(p+q))+(1−q)(q(p+q)−1) | H(p,q)R |

[loss_arcs.cpp](loss_arcs.cpp) integrates on dyadic squares
of the p,q triangle. A diagonal square gets half weight.
Skip cells with H nonpositive at the upper corner. In a
cell with H positive at the lower corner the arc is present
throughout. These tests follow by solving H > 0 for q.

At the midpoint choose the endpoint giving the actual L.
For an upper bound this choice may be held fixed on the
cell when D stays positive. The full arc always suffices.
Using u⁎ when it moves past 1 only increases the angle,
since u traces the same oriented line section further and
D stays positive. Similarly, when bounding the minimum
with a fixed gap a one can keep the branch used at the
midpoint throughout. Thus it suffices to bound the pure
second derivatives on each smooth branch of

    ρ θ / π,       ρ = 12/(πR³),

where θ is a constant angle at most π/2 or arg(D+iN).
On a diagonal cell the positive lower corner test puts
the midpoint on the full branch, whose symmetric extension
bounds both triangles.

Here are explicit bounds, differentiating with respect to
either coordinate. For the full and truncated formulas in
that order, |D′| ≤ 2,5. With Z = D+iN the bounds on |Z′|
are 4,7 and on |Z″| are 4,14, directly by differentiation
on 0 ≤ p ≤ q ≤ 1 and H > 0. For instance in the second
case |D″| ≤ 10, |N′| ≤ 2√3+1 and |N″| ≤ 2√3+5.
For a lower bound 1/L₀ on D throughout the cell use the
midpoint value minus the |D′| bound times the side length,
then round down to a power of two. By differentiating
log Z, bound |θ′| by |Z′| L₀ and |θ″| by
|Z″| L₀ + |Z′|² L₀². With ρ, |ρ′|, |ρ″| bounded by
4,12,72 this gives the respective second derivative bounds

    36 + 38 L₀ + 22 L₀²,         36 + 75 L₀ + 66 L₀².

For side length w the error in a cell **average** is at
most this bound times w²/12 by midpoint integration once
in each variable. Subdivision depth affects accuracy only.
At depth 22 use the uniform upper bound 2 for an unresolved
cell, since its integrand is at most 4·(1/2).

The function U sums the area-weighted upper midpoint
values with a single added constant for the errors and
unresolved cells. Each midpoint uses one upward-rounded
density and min(a, upward-rounded angle)/π. This proves
concavity. The program groups the angular thresholds to
evaluate the sum at all sixteenth-degree grid points.
Dropping 44 low bits after adding a unit in the last
retained place, then rounding up to trillionths, adds
less than two trillionths.

Both C++ programs correct integer square roots by exact
comparison. For atan here use the power series through
degree 39 at arguments up to 1/2, reducing around π/4
or π/2. With unit 2⁻³⁶, the rounded input changes atan
by at most one unit. Successive downward-rounded powers
of this rounded input have errors below two units by induction.
The twenty terms lose less than 60 units, the series
tail less than one. The allowance of 72 also covers the
π constant. In 128-bit intermediates the coordinate scale
is 2²³. Midpoint masses including areas sum to at most
4·2³⁶·2⁴⁶, and the extra angle scale 180·2²³ is below
2³¹.

## 7. Certifying the restoration integral

Integrate in p,q,u, taking v = (1−pu)/q and W = √(1+u²+v²).
The angular speed of y in §1 is R/(qW²) in radians per
unit u, by the cross product of y with its derivative.
Including the factor 1/4 of §3 the density is

    3/(π² q R² W²).

Use only boxes with 0 < p < q < 1, 0 < v < u < 1 and
p+q > u+v. The two arc distances tested in §3 have tangents

    (u−u₀)R/[q(1+u u₀+v)],      (1−u)R/[q(1+u+v v₁)].

Require them below tan a and tan 10° respectively. Along
the specified direction, the other neighbour of y is

    z = W x + tan(b) (x × y).

Its third coordinate is positive since qu > pv. Put

    D = (u+v)(qu−pv) + p−q+u−v.

Require D > 0 and

    (p+q−u−v)W / D < tan b < (1−p)W / [q(1−u)+v(1+p)].

The right inequality makes z₁ < z₃, and z₂ < z₃ is
automatic. Both are positive by u z₁ + v z₂ = z₃.
The left inequality makes the score of z smaller than
that of y. This is the required second conflict.

[restore_leaf.cpp](restore_leaf.cpp) uses boxes of side
1/2048, restricted to p in [6/16,14/16], q ≥ 11/16
and u ≥ 12/16. Omitting boxes only weakens the gain.
For each box, take lower and upper endpoints in the
formulas above, rounding outwards with coordinate unit
2⁻¹⁹. In particular use the lower endpoint of every
positive denominator for an upper bound on a fraction,
and conversely. Find the first eighth-degree grid angle
certifying the a test and the range of complete b bins
certified, counting zero outside the grid through 60°.
Endpoint equalities on faces of boxes are immaterial.
Add the lower density rounded down to billionths to
all these entries, then divide by 2048³ and round down
again. No assumption on the distribution of a,b enters.

## 8. Replay

Run here with standard Python and a C++20 compiler supporting
signed 128-bit integers, with assertions enabled.

    TMPDIR="$HOME/tmp" python3 -B two_holes.py

[two_holes.py](two_holes.py) checks the π constants by
Machin's formula and the tangent bounds by alternating
Taylor sums. It compiles both programs, checks (1) on
the bins and (2) for the other degrees and splits,
and verifies the two final bounds in trillionths. A
replay with undefined-behaviour checks enabled for the
C++ programs gave identical integer tables.
