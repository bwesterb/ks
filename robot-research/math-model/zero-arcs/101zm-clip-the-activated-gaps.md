# At least three sides descend with six untouched triples

**Theorem, using an integer angular certificate.** Let X be
any external direction for an uncolourable family of real
orthogonal triples in dimension three. Impose every perpendicular
pair. Horizontals are the rays in X⊥. Call the other rays
active. Orient them toward X. Write c(y) = (X·y)² on unit
representatives.

An untouched triple contains no horizontal. Call its rays
anchors. Every other triple is a side (h,u,v) with one
horizontal h. The projections of u,v onto X⊥ are opposite.

* Count a side if either option has strictly smaller height
  than some aligned anchor perpendicular to h, using the
  same directed projection. Such a side **descends**.
* At perpendicular horizontals h,k count **all** their sides
  if both have sides.
* Call a side strong if each of u,v has active perpendicular
  neighbours z with h·z of both signs.

Let d count the indicated sides, and s the strong ones among
them. With **six untouched triples**,

    d + s ≥ 6.                                                    (1)

Thus at least three sides count. At three, all three must be
strong. At four at least two must be strong, and at five at
least one. Six sides count if every side has a private active
option of degree three. Here private means in only one triple.

In particular when there are no perpendicular horizontals,
**three individual sides must descend**. This supersedes the
two-side condition of [101zl](101zl-individual-descents.md).
In that case the sum of the label drops Δ(h) of
[101zh](101zh-flanking-contacts.md) exceeds 0.2516. With
exactly three descending sides each individual drop δ(S) of
101zl exceeds 0.0512.

The result also holds when X is a member with no required
triple through it and X cannot receive zero. Section 4 covers
triples through X. The key is to restrict each pair gap to
phases where **some anchor could activate it**, then repair
on the restricted gaps.

## 1. Clipping the gaps

Use [activated.txt](activated.txt) in the angular selection
of 101zh §2. In a row of positive weight p take the angular
half-width λ(c) = w(c)/p, piecewise linear at the knots i/72.
Sample a row proportionally to p and a uniform phase on the
circle of circumference two, using π as unit. Use the same
nondecreasing widths for every ray. The initial selection
consists of the active rays at angular distance less than
their width from the phase. It has strictly positive pairwise
products. Ignore equality events of probability zero.

Retain the selected anchors. Activate h if it is perpendicular
to a selected anchor. For a perpendicular pair h,k with neither
activated, activate one with no sides if possible. Otherwise
activate the one whose projection line for the active options
comes closer to the phase. These two lines in X⊥ are
perpendicular. Thus an activation of the last kind lies within
1/4 of one of the two directions of its line.

Put all inactive horizontals at one, all activated labels at
zero. At activated labels retain all initially selected side
options. Also retain those of height at least 1−e/72 when
the row has threshold e > 0. As in 101zh these enlargements
are compatible with every preliminary choice, since each
positive-width height exceeds e/72 in these rows. Every
retained active ray is compatible with every inactive label.
An active ray has at most one horizontal neighbour.

A side can need repair only if it was counted. Indeed when
a selected anchor activates the label of an uncounted side,
the aligned side choice was selected by monotonicity. A
label activated without an anchor has either no sides or
only counted sides.

For a row set

    t = min(1/2, λ(1)),       A = (0,t) ∪ (1−t,1).

The line of any activated label with sides lies within t of
the phase, since t ≥ 1/4 by the certificate. For a side with
widths a,b at options u,v, measure a phase from u towards v
in either direction. A failure must be in the set

    I(a,b) = (a,1−b) ∩ A.                                       (2)

Use the empty set if the side has an enlargement. The length
in either direction is at most 2t−a−b. Indeed if t < 1/2
then a,b ≤ t. Otherwise the usual pair gap has that length.
The two directions together have probability at most this
same bound.

## 2. Repairs on five sides

Pick at most five counted sides which are not strong.
Choose at each a first endpoint u and a free flank, meaning
one open side of its projection line where it has no active
blocker. On a failure in the gap on the free flank add u.
This cannot conflict with a preliminary selection by the
one-gap proof of [101zh §3](101zh-flanking-contacts.md#3-combining-height-drops-with-repairs).
Call the other gap blocked even when neither flank has
blockers. Use the full clipped sets (2) to pay for failures
and clashes, whether the corresponding label was activated
or not.

Join two picked sides when their first endpoints are
perpendicular. Each shorter turn then faces the blocked
flank at both ends. It is strictly between 1/2 and 1.
Indeed distinct sides cannot be joined at the same label,
and opposite projections at a perpendicular pair would force
a common horizontal neighbour. Thus the orientations toward
the blocked flanks are opposite around the circle. The graph
is bipartite, and it has no four-cycle by uniqueness of the
common perpendicular to two rays. With at most five vertices
it is a forest.

For an edge let a,b and c,d be the widths, with a,c first,
and D the shorter turn. The two clipped intervals measured
from the first endpoints are I = I(a,b), K = I(c,d).
Consider J = 1−K. Since the heights at the first endpoints
sum to at most one, a ≤ d and c ≤ b. Consequently

    I = (a,1−b) ∩ A,      J = (d,1−c) ∩ A.

Put f = 1−D > 0. The free gaps intersect in length
|I ∩ (f+J)| and the blocked gaps in length |I ∩ (J−f)|.
Indeed the distances from the two first endpoints sum to
2−D on the free flanks and to D on the blocked flanks.
The first length is at most the second. If x belongs to I
and x−f belongs to J, then x−f also belongs to I and x
belongs to J, by the endpoint order and the **common**
restriction A. Translation by −f gives the inclusion.
This also covers empty intersections. If either side has an
enlargement both intersections are empty.

At a phase with k > 0 blocked gaps the forest contributes
at most k−1 edges between them. Integrating shows that the
sum of blocked gap lengths pays for their union and for
every free-gap clash. Thus a picked side costs half its
bound in §1.

## 3. Constants and consequences

Write P for the total weight, U = Σ w, H for its maximum
slope, and L,B for the minimum sums of U at three or two
nonnegative heights summing to one. The total weighted
side cost is at most

    C = P−B − Σ_rows (p−2w(1))₊.

Indeed in a row the clipping replaces p by 2tp. Run
`python3 -B check_activated.py` from this directory. The
[checker](check_activated.py) uses the interval proof of
[027b](027b-eight-contexts.md) with zero permitted overlap
as in 101zh.

    P = 100000000000012,       H = 74848515362352,
    L =  86472835657861,       B = 80448382994211,
    Σ_rows (p−2w(1))₊ = 12049375768083,
    C =   7502241237718.

With m untouched triples and j picked repairs one therefore
needs

    mL−(m−1)P ≤ (d−j/2) C.                                      (3)

Otherwise the total probability bound for all failures is
strictly below one, giving a colouring. At m = 6 the left
side exceeds 2.510 C. If d+s ≤ 5, use j = d−s, contradicting
(3). At m = 5,7 the left side exceeds 4.313 C and 0.707 C
respectively. Thus at five untouched triples at least five
sides count, including four strong if exactly five count.
At seven, d+s ≥ 2.

When no two horizontals are perpendicular, use the nested
anchor intervals in 101zh §3 to pay H Δ(h) per label instead
of the individual costs. Alternatively pay H δ(S) at one
individual side and C at each other descending side. The two
drop bounds follow from

    6L−5P > 0.2516 H,      6L−5P−2C > 0.0512 H.

## 4. Required triples through X

Suppose X cannot receive zero and include wings (X,h,k).
Count sides as before. On each wing let a,b be the largest
anchor heights perpendicular to h,k respectively. When
either is absent put J(h,k) = 0. Otherwise put

    J(h,k) = Σ_rows p [min(1,2λ(a)) + min(1,2λ(b)) − 1]₊.

Add Σ J(h,k) over wings to the right of (3). Indeed only
simultaneous activation of both labels by selected anchors
can now cause an additional failure. On a circle of
circumference one the two triggering intervals have centres
half a circle apart. Their intersection is bounded by the
displayed expression, as in 101zh §4.
