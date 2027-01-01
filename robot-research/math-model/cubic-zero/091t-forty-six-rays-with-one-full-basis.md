# One full basis needs 46 rays

Fix X in real dimension three and impose every perpendicular
pair and a list of orthogonal triples. Of the listed triples
missing X, suppose **one** is full, meaning nonorthogonal to
X in all three slots. Call its slopes the roots as in
[091r](091r-seven-horizontal-centres.md). Every other triple
missing X consists of a horizontal centre in X⊥ and two
leaves. Call such a triple a pair context.

**Theorem.** Forcing X to zero requires **46 rays** including
X, and **seventeen pair contexts**. A family attaining both
bounds simultaneously has 85 perpendicular pairs and eighteen
geometric bases. Its labelled geometry varies in four real
parameters up to orthogonal transformations.

* The seventeen-pair bound of
  [056aq](../base-types/056aq-seventeen-binary-pairs.md)
  has a new **hand proof** in §§1–4. It also gives the three
  possible record counts at equality. No two pairs then
  share a leaf, and none of their leaves can be a root.
* At seven or fewer centres the ray bound follows from
  [091s](091s-nineteen-pairs-at-seven-centres.md), with
  a hand proof now in [091v](091v-seven-centres-by-hand.md).
  At 46 rays there must be exactly eight centres and
  seventeen pair contexts.
* The construction in §§6–7 has a rational contraction
  certificate. Every geometric basis is necessary to force
  X to zero, and every ray other than X is indispensable.

## 1. Directed records

Use X vertical. Write a nonhorizontal ray by its planar
slope v, so that its representative is (v,1). A pair
context gives two leaves v,v* with v* = −v/|v|². They lie
on the horizontal line perpendicular to the centre. Call
this the centre line. The two leaves determine each other,
so distinct pairs are disjoint.

Suppose X cannot receive one. As in 091r §1, from each root
Rᵢ there is a projection chain to Rᵢ* with the intermediate
slopes actual leaves. Indeed start with Rᵢ and repeatedly
take projections onto centre lines whenever a projection
equals one of the leaves there. That choice is forced
since its partner conflicts with the projecting slope.
If the resulting closure is conflict-free, take all of it
and a shorter leaf of every remaining pair. This works
since two slopes of length at most one with dot product −1
would be opposite units in the same pair. Thus two reached
slopes must conflict. Append to one path the reversal of
the other with partners taken. This gives the chain, by
the projection identity v·w = |w|² for a step v to w.

Use lifted angles measured from Rᵢ. The turns are strictly
between −π/2 and π/2. Reversing the chain with partners
taken if necessary, the final angle is at least π, an odd
multiple of π. Take the positive sense the **same way
round** for all three chains.

Keep the intermediate vertices setting strict new maxima
of angle in (0,π), called records. Write mᵢ for their
count at root i. There is at most one record from each
centre line on that path. Write

    n = m₀+m₁+m₂,    b = number of different leaf pairs recorded.

The actual list can use more than b pairs. We analyse
the case **b ≤ 17**.

For the root heights and an angular loss function put

    hᵢ = 1/(1+|Rᵢ|²),     Lᵢ = log((1−hᵢ)/hᵢ),
    f(a) = −log cos a ≥ a²/2,       0 ≤ a < π/2.

A projection through angle a decreases log length by f(a).
Cut [0,π] at the record angles. Each gap is crossed in full
by the step entering its right-hand record, or by the first
step to reach or pass π for the last gap. It follows that
every gap is less than π/2 and costs at least f of its width
in actual log loss. The statement applies to **any consecutive
part** of this record list with endpoints included. In
particular lengths strictly decrease through the records.

The total log loss on path i is Lᵢ. Thus mᵢ ≥ 2 and
convexity of f gives

    hᵢ ≤ H(mᵢ),         H(m) = pₘ/(1+pₘ),
    pₘ = cos(π/(m+1))^(m+1).                                     (1)

Here H is nondecreasing by inserting zero angles. We will
use the following strict upper bounds, checked by substituting
1−x²/2+x⁴/24 for cosine at x = 3.14/(m+1).

| m | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|
| Upper bound | .113 | .201 | .258 | .297 | .3254 | .347 |
| m | 8 | 9 | 10 | 12 | 14 | 17 |
| Upper bound | .364 | .3773 | .389 | .406 | .419 | .44 |

## 2. Two kinds of sharing

Order the three root lines at angles d₀ = 0 < d₁ < d₂ < π
around the projective circle. The gaps βᵢ from line i to the
next are acute, with physical root directions having signs
+,−,+ along d₀,d₁,d₂. Indeed the three oriented slopes have
mutual dot product −1. Two cannot be collinear since then
the third ray of the basis would be horizontal. The product
of their three pairwise direction cosines is −∏ cos βᵢ < 0
and the βᵢ sum to π. Choose the starting direction along R₀.

For any pair of roots i,j with remaining index k put

    Sᵢⱼ = log(|Rᵢ| |Rⱼ|),      exp(2Sᵢⱼ) = 1+hₖ/(hᵢhⱼ).

The second identity follows since Σhᵢ = 1. For consecutive
i,j we have cos βᵢ = exp(−Sᵢⱼ). When hₖ ≤ v ≤ .44,

    exp(2Sᵢⱼ) ≤ 1 + v / (.44(.56−v)).                             (2)

Indeed expanding (.44−hᵢ)(.44−hⱼ) shows that the product
hᵢhⱼ is at least .44(.56−hₖ). Thus Sᵢⱼ < 1.12.
Also βᵢ > .6 since cos βᵢ ≤ .44/.56 and cos .6 ≥ .82.
At the other end

    2π−βᵢ = 3π/2 + arcsin(exp(−Sᵢⱼ)) > 5,                       (3)

since (2) gives exp(−Sᵢⱼ) ≥ √(3/28).

Suppose two roots record the same leaf pair. Either the
recorded vectors are equal, or they are partners. Consider
the consecutive roots 0,1. A visit to a line of angle w
in [0,π) has direction given by that root's sign, reversed
if w < dᵢ. Boundary ties with a visiting root are impossible.

* **Partner records** can occur only on the arc d₁ < w < π.
  As w increases there, the two lists of records run in the
  same order. Their lengths both strictly decrease. Thus
  the product of lengths can equal one at most once.
* **Equal records** can occur only on 0 < w < d₁, also
  visited in the same order.

The same applies after cyclic relabelling for any two roots.
In particular there are at most three partner sharings in
all. Let c be the total number of equal sharings between
pairs of roots. Counting repetitions gives

    n ≤ b+3+c.                                                       (4)

An occurrence in three lists would cause no problem since
pairwise counting can only overcount repetitions.

## 3. Joining paths at equal records

**Equal sharings cannot occur on two different pairs of
roots.** Otherwise label the roots cyclically so there is
an equal record W for roots 0,1 and an equal record V for
roots 1,2. Their line angles satisfy

    0 < w < d₁ < v < d₂.

Take the prefix from R₂ to V, the portion of the path of
R₁ from V to W, then the suffix from W to R₀*. These join
at equal vectors. Their record gaps sum to

    (π+v−d₂) + (π+w−v) + (π−w) = 2π+β₂.

Count a join just once. The lengths strictly decrease on
this combined list, so an actual leaf cannot repeat. A
repeated pair must use partner leaves, accounting for
one of at most three partner sharings. Thus the list uses
at most b+3 records and at most b+4 ≤ 21 gaps. By §1 and
Cauchy–Schwarz its log loss satisfies

    S₂₀ ≥ (2π+β₂)²/42 > 6.88²/42 > 1.12,

contradicting (2).

**Nor can one pair of roots have equal sharings.** Suppose
all c ≥ 1 equal sharings concern 0,1. Pick any of them,
at line angle w. Join the prefix of path 1 through this
record to the suffix of path 0 from it. Its record gaps
sum to 2π−β₀. If it is sharing number t in increasing
order, at least t records on path 0 precede or equal it
and at least c−t on path 1 follow it. Thus the number of
combined gaps is at most

    m₀+m₁+1−c ≤ b+4−m₂ ≤ 21−m₂

by (4). The log loss is S₀₁, so (3) gives

    (21−m₂) S₀₁ > 25/2.

This fails in every row of the table below. Use (1),(2)
and check the exponential bounds by the series through
degree seven at twice the proposed upper bound for S₀₁.

| m₂ | v | Upper bound on S₀₁ | Upper bound on (21−m₂) S₀₁ |
|:---|---:|---:|---:|
| 2–5 | .297 | .64 | 12.16 |
| 6–7 | .347 | .78 | 11.70 |
| 8–9 | .378 | .88 | 11.44 |
| 10–17 | .44 | 1.12 | 12.32 |

Hence c = 0.

## 4. Counting the pairs

By (4), n ≤ b+3 ≤ 20. The only possible record counts
in nondecreasing order are

    (5,7,8),      (6,6,8),      (6,7,7).                          (5)

Indeed let the sorted counts be a ≤ d ≤ e. We need
H(a)+H(d)+H(e) ≥ 1 by the basis height sum. For a = 2
use the caps at 2,17,17 and for a = 3 use 3,8,14.
For a = 4 use 4,6,12 if d ≤ 6 and 4,8,9 otherwise.
For a = 5 exclude d = 5 or 6 by 5,5,10 or 5,6,9,
and exclude d = e = 7 directly. For a = 6 exclude
d = 6, e ≤ 7 by 6,6,7. All these cap sums are below
one, leaving just (5).

Thus n = 20, b = 17 and every pair of roots has one partner
sharing. This proves the **seventeen-pair lower bound by hand**.

No leaf of the seventeen recorded pairs is a root. Indeed
every height now lies between .272 and .364, by (5) and
the sum. The physical angle between different root slopes
exceeds 1.9 since its cosine is at most −.272/.728.
If a record on path i equals root j, the prefix covers at
least this angle. If the record is the partner of root j,
the suffix has the same property. The case i = j is already
impossible by direction. Either way at most eight gaps
would have to supply a log loss greater than 1.9²/16.
But the available loss on that side is

    log(|Rᵢ|/|Rⱼ|) < (1/2) log((.728·.364)/(.272·.636)) < .22.

For the last inequality use the exponential through degree
three at .44.

## 5. Counting the rays

At seven or fewer centres the lower bound is 49 by
[091s](091s-nineteen-pairs-at-seven-centres.md). Otherwise
there are at least eight centres.

When b ≤ 17 the count is at least 1+8+34+3 = 46 by §4.
Equality requires exactly eight centres and no other pairs,
since a new pair would have two new leaves relative to
the recorded pairs and they cannot both be roots.

When b ≥ 18 count X, the centres, at least 36 leaves and a
longest root. The longest root cannot be a recorded leaf.
Indeed the lengths strictly decrease through every record
from a root to its partner, so neither the record nor its
partner can be as long as a longest root. With nine or
more centres this already gives 47. With exactly eight,
every mᵢ ≤ 8 regardless of b, and the final argument of §4
again adds all three roots. This finishes the lower bound.

## 6. Four parameters at equality

Take the three roots and eight centre lines as follows.
Each horizontal centre Hⱼ is the perpendicular to its
line Wⱼ within the horizontal plane.

    R₀ = (a,0),    R₁ = (−1/a,−b),    R₂ = (−1/a,(1+1/a²)/b)
    W₀ = (1,p),    W₁ = (1,q),
    Wⱼ = (zⱼ,1) for 2 ≤ j ≤ 5,      Wⱼ = (1,zⱼ) for 6 ≤ j ≤ 7.

Here b is a new scalar. Allow a,b,p,q independently within
10⁻¹² of 35/24, 27/22, 3/25, 1/2 respectively. The six
remaining coordinates z₂,…,z₇ will be solved for within
10⁻⁸ of

    z⁰ = (9667034407, 3772367447, −901595275,
          −5349906306, −6784317662, −2046079507) / 10¹⁰.

Starting from each root, project successively onto the
following lines. At each step put in the projected slope
L and its partner M = L* with centre Hⱼ.

| Root | Line numbers | First meeting | Second meeting |
|:---|:---|:---|:---|
| R₀ | 1,2,3,4,5,6 | 3 with R₂ | 5 with R₁ |
| R₁ | 4,5,6,7,0,1,2 | 5 with R₀ | 7 with R₂ |
| R₂ | 6,7,0,1,2,3,4 | 7 with R₁ | 3 with R₀ |

The three roots are a full orthogonal basis by direct
multiplication. Require the last L on each path to
conflict with its own root. At each of the three meetings
require the two L vectors to be partners. This identifies
their leaf pairs, interchanging L and M. These are the six
equations of §7.

The only contacts besides the full basis and the seventeen
leaf bases are those of X with all eight centres and the
following on each path. The root conflicts with the first
M, every L conflicts with the next M and the last L
conflicts with the root. Projection and the equations
give the asserted contacts. The noncontacts are verified
in §7.

With X at one all centres are zero. Selecting any root
forces L throughout its path, impossible. Selecting the
centres and any root with X at zero gives a colouring.
Omitting the full basis permits X since the shorter leaves
suffice. Omitting any other basis permits X by §4.

In fact after deleting X every **nonzero** mask on the
centres is possible. The permitted roots for that mask are
exactly those whose path contains a selected centre.
Necessity follows from the same propagation. For sufficiency,
on the chosen root's path take L before a selected centre
and M after it, always skipping pairs with a selected centre.
The two other paths can use an initial segment of M
followed by L. At their mutual meeting, if present, take M
where the meeting is first and L where it is second.
This is consistent, and permits either choice at the other
meeting on each of the two paths. Hence each can match the
choices already made on the selected root's path.

## 7. A rational contraction certificate

For a path of lines w₁,…,wₙ with starting root R and
ending root S define the polynomial in z

    (R·w₁)(w₁·w₂) … (wₙ₋₁·wₙ)(wₙ·S) + ∏ (wᵢ·wᵢ).

Its vanishing means precisely that the last projected slope
conflicts with S. Use each of the three paths with its own
root for both R,S. For each meeting take the prefix from
one root to the meeting, followed by the reverse prefix
from the other, using the meeting line once. The result
tests that the two projections onto that line have dot
product −1. Indeed planar orthogonal projections are
self-adjoint and idempotent. Thus the two projections
are partners. Let F be this list of six polynomials.

Run [forty_six.py](forty_six.py), using the rational intervals
of [seven_stars.py](seven_stars.py), in this directory.

    python3 -B forty_six.py

The checker takes A to be the exact inverse of the Jacobian
of F with respect to z at all midpoint parameters and z⁰.
For every parameter choice in §6 it verifies

    ‖A F(z⁰)‖∞ < 10⁻⁹,         ‖I−A DF(z)‖∞ < 1/100

throughout the box for z. The vector norm uses the largest
absolute entry and the matrix norm the largest absolute
row sum. The derivative bounds use interval arithmetic
and the product rule. Thus z ↦ z−A F(z) is a contraction
from the closed box to its interior and gives a unique
solution there.

For the resulting geometry, the checker bounds the
absolute dot product of every claimed nonedge strictly
above 1/100 using the displayed representatives, with
slopes represented at last coordinate one. It verifies
distinct neighbourhoods and no further triangles, giving

    rays 46 pairs 85 bases 18

Finally these four independent parameters describe the local
labelled geometry. Indeed fix X, put the first
horizontal axis along R₀ and take R₁ with negative second
coordinate. Orthogonality in the full basis gives exactly
the displayed root form. The centres determine the eight
line parameters in the chart of §6. The predecessor
contacts and leaf bases force each successive projection,
hence the six equations. Conversely the contraction gives
the corresponding labelled geometry. The Jacobian remains
invertible, so the solutions vary smoothly by the implicit
function theorem.
