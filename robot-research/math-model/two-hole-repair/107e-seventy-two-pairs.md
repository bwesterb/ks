# Two holes on thirty rays with 72 perpendicular pairs

**Theorem, using computer-assisted integrals.** Let each of thirty
distinct real rays in dimension three belong to a geometric basis
of the set. If there are at most **72 perpendicular pairs**, a
proper three-labelling of the graph is possible after deleting
at most two vertices.

By [107d](107d-erased-neighbour.md) it suffices to treat exactly
72 pairs. The final mean number of erasures is at most
**2.999920461448**. By [104d](../projective-incidences/104d-seventy-five-on-thirty.md)
the open range for a covered example requiring three holes is
now 73 to 75 pairs. Converting a two-hole labelling to a KS
colouring remains a separate problem.

There are three changes to the proof of 107d.

* A ray can take a label used by a single neighbour even when that
  neighbour changes label too. The new integral includes changes
  across two short gaps.
* We split the gain on each comparison of gaps into two functions
  of one angle each. This makes it possible to count the full
  circular pattern at a degree-five ray, including tiny gaps.
* An antisymmetric table on the two slots of each edge cancels
  from the sum. The remaining terms detect both edges across
  the degree cut and their concentration at degree-six rays.

Sections 1–3 give the count. Sections 4–8 prove its local estimate
and describe the computer checks. Use **millionths** for probabilities
and expectations, and degrees for angles throughout.

## 1. The local estimate

Use all perpendicular pairs. In a random orthogonal frame give
each ray the label of its largest absolute coordinate. Of the two
ends of each conflict, meaning equal labels on an edge, erase
the one with larger score. The score is the sum of the two smaller
absolute coordinates divided by the largest. Ignore all ties of
probability zero.

Fix a geometric basis through each ray. Its two mates split the
projective circle of neighbours into halves of 90° each. Count a
gap on a half of **one or two** gaps as long, and a gap on any
other half as short. The slot of a neighbour has number i in
{0,1,2}, counting the long gaps next to it. The opposite number
j is read at the other end of the edge. A slot numbered 1 is
always a mate in the chosen basis.

For a half with t gaps take as allowance

    a + (t−2)(b−a),     a = 48044.674420,     b = 54845.757597.

This is the line of [062h §1](../frame-cover/062h-sixty-nine-pairs.md).
The 60 halves have 144 gaps, so the first mean of the erasure
count is at most

    36a + 24b = 3045906.461448.                                  (1)

Here are lower bounds on the **total savings** from this allowance,
including changes and restorations. Use the rows of this table,
summing over vertices. In the last column sum over the slots at
that vertex. Call a ray mixed if it has both a long and a short
half.

| Degree d | Constant | Per slot |
|---|---:|---|
| d ≤ 4 | 1473 + 2000(4−d) + 2000 [a half has one gap] | D(i,j) + 107 [j < 2] + 46.1 [j = 0] |
| d = 5 | 1817 | D(i,j) |
| d ≥ 6 | 639 + 250 [mixed] | D(i,j) + 488.7 [j = 2] |

Rows and columns in D are indexed by 0,1,2 in this order.

    D = [    0    601.3   475.6 ]
        [ −601.3    0     242   ]
        [ −475.6 −242       0   ]

The proof of these local bounds is below. No lower bound on
an angular gap or assumption on basis multiplicities enters.

## 2. Counting the slots in the whole graph

Let p,h count rays of degree five and at least six respectively.
Call those k = p+h rays high and all others low. Use

    X = Σ_{d≥6} (d−6),     d₀ = Σ_{d≤4} (4−d),
    p + 2h + X − d₀ = 24.

The induced graph on the k high rays has at most U(k) edges, where
by 062h §3

    U(k) = floor((11k² + 469k − 250)/312)      for k ≥ 8.

Use binom(k,2) below eight. Define

    M = max(0, 4p + 6h + X − 2U(k)),
    Z = max(0, max_{i=1,2,3} [
        6h + X − floor((binom(h,2) + k binom(i+1,2))/i) ]).

At least 5p+6h+X−2U(k) edges lead from high to low. A degree-five
ray has at most one slot numbered 2, by the splits 2+3 or 1+4.
A ray of degree at least six has none unless mixed, in which
case it has at most one. Thus the low slots with j < 2 number
at least M minus the number of mixed rays of degree at least six.

There are at least Z edges from the h rays to low rays. Indeed
write tᵧ for the number of neighbours of y among those h rays.
Any two have at most one common neighbour. Therefore

    Σ_{y high} binom(tᵧ,2) ≤ binom(h,2).

Apply i t ≤ binom(t,2) + binom(i+1,2) to bound the number of
incidences from the h rays to high rays. Subtracting from 6h+X
gives Z.

These Z edges earn an additional 46.1 at the low end and 488.7
at the high end, subject to the following losses.

1. For a mixed ray of degree at least six, up to three slots
   can be nonzero. Its 250 pays for 3·46.1 and the possible
   loss of 107 in M.
2. A low ray whose slots are not all numbered 2 has a half of
   one gap. Its 2000 bonus pays for up to 4·488.7.

The D terms sum to zero. Consequently §1 saves at least

    1473(30−k) + 1817p + 639h + 2000d₀ + 107M + 534Z.             (2)

## 3. Finishing the count

Minimise (2) over h,p ≥ 0, h+p ≤ 30, 0 ≤ d₀ ≤ 2(30−k),
with 0 ≤ X = 24+d₀−p−2h ≤ 23h. The lower bound on each degree
is two by coverage. The least value is **45986**, attained in
this relaxation at

    p = 12,    h = 6,    X = d₀ = 0,    M = 10,    Z = 3.

Thus the resulting mean is at most

    3045906.461448 − 45986 = 2999920.461448

millionths. The number of holes is integral, so some frame
leaves at most two.

## 4. Enlarging the change at one neighbour

Use [107d §§1–3](107d-erased-neighbour.md#1-three-simultaneous-operations).
Keep its first two operations. In local signed and permuted
coordinates put

    x = (p,q,1),     0 < p < q < 1,      X = ‖x‖.

Here p and X have local meanings. Recall the operations.

* A restoration returns an erased ray x to label 3 when its
  unique conflict neighbour was also erased. Use the events from
  [062d §§3,7](../frame-cover/062d-two-holes-through-twenty-nine.md),
  requiring that neighbour to have form (−u,−v,1) with u > v.
  Count only comparisons from a long gap at x with a short gap
  at that neighbour. The gap at x used in this comparison precedes
  the neighbour in order of increasing u.
* The change to an absent label in
  [062i §§1–2](../frame-cover/062i-seventy-pairs.md) requires
  p < 0.46, q > 0.97, no label-2 neighbour, and a first conflict
  of lower score with u < v. The gap after it is at least 19°.
  Use only changes counted there at ends of long gaps.

For the third operation require **p < 0.60 and q > 0.91**.
Let y have original label 2, with

    y = (r,−1,s),     0.50 < r < 1,     s = q−pr,     Y = ‖y‖.

As in 107d §2, take A from y at x towards decreasing r and B
from x at y towards x × y. Write

    K = p+qr,     L = 1+qs,     T = r−ps,     x × y = (L,T,−K),
    U = X y − tan(A) (x × y),       V = Y x + tan(B) (x × y).

Use A,B below 60°, with U the next neighbour z at x and V the
neighbour erasing y. The tests on the first conflict of x are

    0 < −U₁ < −U₂ < U₃,       −U₁−U₂ < (p+q)U₃.

If p > 0.45 require also

    −U₁/U₃ > 5(1−q)/2.                                          (3)

At y require

    0 < V₃ < V₂,       0 < V₁ < V₂,       V₁+V₃ < (r+s)V₂.

Allow either of the following.

1. r > s and V₃ < V₁, as in 107d.
2. r < s and B short.

In the second case y still cannot have a counted restoration.
Indeed at y normalise in the order r,s,1. The conflict coordinate
corresponding to r is V₁/V₂. It increases along the rotation
from x, since qL−pT = sX² > 0. Thus the gap preceding this
conflict, needed at y for a restoration, is precisely B and is
short. In either case y cannot retake label 2. A change to a
different label is harmless.

Here are the checks on the two gaps neighbouring A. If both are
at least 20°, use g = 20°. Otherwise round their minimum down to
one of 19,18,17,16,15,14,12,10 degrees, omitting this change if
the minimum is below 10°. Put r₀ = 100/91. When p ≤ 0.22 one may
use r₀ = 1. Require

    (r₀−r)X / (1+rr₀+s(q−pr₀)) < tan g.                        (4)

This covers the arc from y backwards to the point with parameter
r₀. It includes the start r = 1 of the label-2 arc. After y the
gap A passes the end of that arc and reaches z. Thus y is the
unique original label-2 neighbour and z the first conflict.
Change x to label 2.

For g < 20° make one further check. Set

    u* = min(0.60, (1−0.91q)/p),
    θ = atan(X(r+s u*) / (L−K u*)).

Require the denominator positive and θ < A+g. Along the rotation
from y, the first conflict coordinate −U₁/U₃ increases, reaching
u* at θ. Any original label-3 neighbour changing to 2 has first
conflict coordinate below u* by perpendicularity. Thus none can
follow z on this arc.

## 5. Why all changes work together

Only a perpendicular pair with the same new label 2 needs checking.
All operations use original labels, and restorations use the opposite
order of u,v from the changes. If two rays changing to 2 started
from different labels, at least one uses the third operation, since
0.97² > 2·0.46. Call that ray x in §4. Its proposed perpendicular
partner must have form (1,−t,w), with t > 0.91, w < 0.60 and
p+w = qt. In particular p > 0.22. The partner has parameter
1/t between 1 and 100/91 on x's circle, excluded by (4).

Suppose now that both started from label 3, with x the ray of higher
score. Write the other ray as (−u,−v,1). We have

    u+v < p+q,      pu+qv = 1,      q,v > 0.91.

Then u < 0.415. If u ≤ p, use u² ≤ pu = 1−qv. Otherwise v < q
and u²+v²−1 = u(u−p)+v(v−q) < (u−v)(u−p) < 0.
In particular the proposed partner beats x.

The angle to this partner from the start of the conflict arc of x
has tangent bounded as in 107d by

    √(2·0.415² + (1−0.91 Q)²) / [Q(1+0.91)],

where Q = 0.97 for the absent-label operation and Q = 0.91 for
the third operation. The bound is below tan 19° and tan 20°
respectively. This makes the partner the first conflict of x,
using the extra θ test above when g < 20°.

Look back at x from its partner. The tangent of the angle to x
from the start of the partner's conflict arc is

    (1−q)√(1+u²+v²) / [u(1+q)+p(1−v)]
        ≤ √((1−q)²+2p²)/(1+q).                                  (5)

For the inequality use u = (1−qv)/p. The right side is below
tan 19° for the absent-label operation at x, and for the third
operation if p ≤ 0.45. Otherwise (3) bounds the left side by
1.5 / (2.5·1.91), also below tan 19°. Thus x must be its partner's
first conflict as well, again using the extra θ test when needed.
This would require each to beat the other.

Consequently all counted changes and restorations together give
a proper labelling. The probabilities of the gains at any one
ray add, since the unique neighbour y, the first conflict z and
the indicated sides at x,y are determined for each change of the
third kind. For a restoration the corresponding uniqueness was
proved in 062d. The absent-label change is disjoint from both.

## 6. The integral tables

At the edge xy a comparison is a choice of one gap A next to y on
x's circle and one gap B next to x on y's circle. Every gap occurs
in four comparisons. Use bins of width 1/16°. Denote by t the
minimum of the two gaps adjacent to A, rounded down to the list

    20,19,18,17,16,15,14,12,10,8,6,4,2,0.

Write Rₜ(A,B) for the lower bound on the third change when B is
long and Tₜ(A,B) when B is short. Both are zero for t below 10°.
Use zero outside A,B < 60°. As in 107d the probability for a
specified comparison is the integral of

    3 / (π² X² Y²) dp dq dr

over the allowed region. This includes the factor 1/4 for the
two choices of side at each end of the edge, by independent frame
reflections conditional on the two unoriented perpendicular rays.

[transfer_probabilities.cpp](transfer_probabilities.cpp) follows
107d §3. It uses rectangular meshes of widths 1/n, 1/(4n), 1/n
in p,q,r, with n = 2048 for g = 20° and n = 1024 for the smaller
g values. In (4) it uses r₀ = 100/91 throughout the finer mesh.
Besides the tests of 107d the following changes enter the interval
calculation.

* Require r > s or r < s on the entire box. For r < s the new
  test V₃ < V₂ is tan(B)(T+K) > Y(1−q). This branch contributes
  only to Tₜ.
* Condition (3) becomes
  tan(A)[2L−5(1−q)K] > X[2r+5(1−q)s].
  Use the lower bound on the left bracket and upper on the right.
* For θ use upper bounds on u* and the numerator, a positive
  lower bound on the denominator, then round the angle up to the
  grid using the certified tangent lower bounds. Subtract g to
  obtain the additional lower threshold for A.

For the old restoration take Fₜ(A,B) with the other gap at x
required to be at least min(t,10°). Use this same number in the
integral as the upper bound on the distance to the far end of
the conflict arc. Use F₀ = 0. These are the tests in 062d §7
with mesh 1/4096 when t ≥ 10°, otherwise 1/2048. Set F to zero
for A < 10° or B ≥ 60°. Beyond 60° in A use monotonicity.
The free change of 062i has lower bound C(A) for both ends of a
long gap together before the 19° checks. Use its value at the
lower bin endpoint, capped at 400. Each end has half this value.

The initial erasure cost uses the concave upper function U from
062d §6. Use tangent slacks S₄₅ and S₃₀ on long and short gaps
respectively as in 107d §4. Their lower bounds on a bin use the
endpoint nearest the tangent point and a secant there. Use the
following savings from the allowance in §1.

* A one-gap half saves at least 16155. Use no tangent slack or
  C on its single gap.
* A two-gap half saves the sum of its S₄₅ slacks.
* A half of j ≥ 3 gaps saves the sum of its S₃₀ slacks **plus**
  at least 3000(j−3). Indeed b ≥ 3U(30°) and
  b−a−U(30°)+30U′₊(30°) ≥ 3000. Use the secant to 30°+1/16°
  as a lower bound on the derivative.

## 7. Separating the comparisons

[gap_prices.cpp](gap_prices.cpp) gives each comparison two
one-variable contributions, called prices. Use the following
lower bounds, with the subscript at a gap given by t in §6.

| Comparison | Sum of prices | Verified upper bound on this sum |
|---|---|---|
| Long A, long B | Lₜ(A)+Lᵤ(B) | Rₜ(A,B)+Rᵤ(B,A) |
| Short A, short B | Sₜ(A)+Sᵤ(B) | Tₜ(A,B)+Tᵤ(B,A) |
| Long A, short B | Pₜ(A)+J(B) | Fₜ(A,B)+Tₜ(A,B) |

Here the indexed S prices on short gaps are separate from the
tangent slacks S₃₀. In the mixed case we count only events at
the long gap's ray. If t < 10° and the other gap at the comparison
endpoint of A is at least 10°, we can use Pfar(A) instead of Pₜ(A).
The check is Pfar(A)+J(B) ≤ F₁₀(A,B), since the restoration only
needs that one adjacent gap at x. This distinction matters at
degree five.

The proof needs only the tested inequalities and the local
minima below. Here is how the one-variable functions are obtained.
For g = 20° start with

    L₂₀(A) = u − min(200, 8x+1.6x²),      x = A−45°,
    S₂₀(B) = w − min(150, −5.5y+S₃₀(B)/20),      y = B−30°.

Take u,w as large as allowed by the corresponding tests.
For each successive smaller threshold first decrease the new
price as needed for all comparisons to earlier thresholds.
Then for each bin subtract half of the largest positive violation
against bins at this same threshold. Both ends of any violated
comparison subtract at least half the violation. For the mixed
case take

    J(B) = min_A [F₂₀(A,B)+T₂₀(A,B)+min(850,−22x+3.1x²)].

Choose Pₜ and Pfar as large as possible subject to the checks and
nonincrease from earlier thresholds. The program uses integer
roundings and directly checks every comparison inequality,
including nonincrease. Thus these recipes do not need optimality.

### Paying for adjacent gaps

For a gap of bin A use the threshold determined by its lower
endpoint. Start all neighbouring prices at threshold 20°. Define
l,s,m as the maximum losses from 20° down to this threshold
for L,S,P respectively, maximising over all bins. Put m′ = m
if the threshold is at least 10°, otherwise use the maximum
loss from P₂₀ to Pfar. Set c = 200 for a threshold below 19°
and zero otherwise. The program reserves

    dS = 4s,
    dL = 4 max(l,s,m)+c,
    dE = 2 max(l,m)+2 max(l,m′)+c.

A short neighbour can lose at most dS from the four comparisons
on its gap. A long neighbour can lose at most dL, including the
free change at one endpoint. If this long neighbour has a short
gap next to one end and a long gap next to the other, we may
charge just dE to the short gap. The reason is that two of
the four comparisons are at the remote end. When the short gap
is below 10°, use Pfar there, unless the long gap at that end
is also below 10°. The latter's dL then pays for the full loss
there. In general with losses at both ends, paying for the worse
threshold suffices by monotonicity. The two free-change endpoints
are charged separately.

For a long gap A in a two-gap half write k for its number of
mixed comparisons, four minus the sum of opposite numbers at
its ends. For a short gap B its mixed count k is that sum.
Use the entries

    Hₖ(A) = S₄₅(A)+C(A)−2dL(A)+(4−k)L₂₀(A)+kP₂₀(A),
    Gₖ(B) = S₃₀(B)−2dS(B)+(4−k)S₂₀(B)+kJ(B).

Thus a long gap pays its own reserves for two other neighbours.
In G both neighbours are taken short. At an outer short gap
meeting a long one replace one dS by dE, except in the next
degree-five calculation where the actual effect is evaluated.
One-gap halves can use their saving directly. Their L,P prices
are bounded below by −850 each, and a 90° gap never causes a
loss at an adjacent gap.

## 8. From halves to the local estimate

For a two-gap half the indices of its sixteenth-degree bins can
be chosen to sum to 1439, using closed bins at a grid point. For
a three-gap half the indices sum to 1438,1439 or 1440. Minimising
the sum of H or G entries under these restrictions gives tables
indexed only by the two or three mixed counts. All table entries
are nonnegative.

For splits 2+2, 2+3 and 3+3 the slot numbers around the vertex
are respectively

    2222,      12100,      000000.

Test all circular lists of opposite numbers. At 2+3 the two
slots numbered zero cannot both face a 1. Each such incidence
is paired in a basis. Apart from the original pair at the
slots numbered 1, each paired slot needs a mate at 90°.
The two interior slots of the short half are separated by
less than 90°, so only one can pair to the remaining long
interior slot.

At split 2+3 use the following sharper price. Keep the thresholds
of both outer short gaps when minimising the three-gap sum.
At each such gap refund one dS. At the adjacent long gap read
the actual threshold t of that outer short gap. Write i,j for
the opposite numbers at the near and remote ends respectively.
Replace the four prices in H by

    (i+j)Lₜ + (2−i)Pₜ + (2−j)P′,

where P′ = Pₜ at t ≥ 10° and P′ = Pfar below. Halve the C term
at t < 19°. Keep the two dL reserves to cover the possible
additional losses from the other long gap. Minimise the sum of
the two long and three short entries jointly over the two
retained thresholds.

Subtracting the appropriate per-slot terms from §1, the three
least values computed are

| Split | 2+2 | 2+3 | 3+3 |
|---|---:|---:|---:|
| Minimum | 1473.840888 | 1817.455484 | 639.676442 |

This proves the regular cases.

For all other splits share each per-slot term equally between the
two adjacent gaps. The following checks in `irregular` use the
per-slot term for degree at least six.

* In a short half with at least four gaps, an individual G entry
  after the two half-slot deductions is at least 28.516216 when
  both slots are numbered 0. For an outer gap at a slot numbered 1,
  after replacing one dS by dE, it is at least −387.895282.
  Hence the whole half contributes at least 3000−2·400 = 2200,
  including the allowance in §6.
* A two-gap half between short gaps contributes at least
  −482.473000 and a three-gap half between short gaps at least
  319.838221. Thus with at least one half of four or more gaps
  and neither of one gap, even 2200−500 suffices for §1.

Finally, a half of one gap contributes at least
16155−4·850−1000, since every per-slot term is at most 1000.
With such a half the other half contributes at least −3000.
For two or three gaps use the nonnegative tables above. No
reservation is needed for an adjacent 90° gap or its own prices.
At four or more gaps all internal slots are numbered 0.
The preceding test on G entries still works for every internal
gap, as the degree-five deduction is at most the high one and
this case has degree at least five. At the outer gaps the same
conservative dE is allowed. These bounds cover all bonuses in §1
and prove the local estimate.

## 9. Reproduction

From this folder with standard Python 3 and a C++20 compiler
supporting signed 128-bit integers, use

~~~bash
python3 -B seventy_two.py
~~~

[seventy_two.py](seventy_two.py) uses a temporary directory
under `~/tmp`. It replays the original erasure integral, reads
the individual values of the free change from the new table option
of [relabel.cpp](../frame-cover/relabel.cpp), and generates both
pairs of tables in §6. The tangent enclosures through 80° use
the same alternating sums as 062d. The driver checks the bounds
of §5 and minimises (2). The discrete verifier uses integers in
trillionths throughout.

For the volume sums the largest mesh has 4096 divisions in
each coordinate, restricted to the box ranges of 062d §7.
Fewer than 3.4 billion cells can contribute to one restoration
sweep. In that region every rounded density is below 10⁹ in
billionths. Each cell gives two signed difference updates in
any one restoration table. The other meshes have fewer than
one billion cells and at most four signed updates per cell
per table. Prefix sums in each coordinate still fit in signed
64 bits. As in 107d use 128-bit intermediates for the angular
tests and densities. The new tables were reproduced with
undefined-behaviour checks enabled, and that build of the
price verifier gave the same minima.
