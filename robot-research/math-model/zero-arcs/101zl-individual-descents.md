# Counting the individual sides that descend

The stronger [101zm](101zm-clip-the-activated-gaps.md) now
requires three individual sides at six untouched triples.
It uses the activation rule introduced here.

**Result, using the table of [101zh](101zh-flanking-contacts.md).**
Fix a direction X which cannot receive zero in a finite real
family of required orthogonal triples with all perpendicularities
imposed. This includes an external direction in a KS family.
Assume no two rays perpendicular to X are perpendicular to one
another. Call these rays horizontal and all other rays besides
X active. The triples are untouched triples on active rays and
sides (h,u,v) with one horizontal h. Call a ray in an untouched
triple an anchor.

Use unit representatives of the active rays oriented toward X.
Write c(z) = (X·z)² for height. Call a side S = (h,u,v)
**descending** if some anchor y perpendicular to h has the
same directed projection onto X⊥ as one of u,v and strictly
greater height than that option. Call y a trigger for S.
In each direction on the projection line of S take the largest
positive height difference of this kind, or zero when absent.
Write δ(S) for the sum in the two directions.

A strong side has, at **each** option x, active blockers z
perpendicular to x with h·z of both signs. With exactly six
untouched triples,

* at least **two individual sides** must descend,
* at exactly two, both are strong and **each δ(S) > 0.08129**,
* at exactly three, at least one is strong.

In particular, when every side has a private active option of
degree three, at least **four individual sides** must descend.
With seven untouched triples and just one descending side, that
side is strong. The improvement over 101zh is that the other
sides at the same horizontal need not be counted.

For an example of the numerical restriction, suppose there are
just two descending sides, they have the same horizontal h, and
its only anchor neighbours are one option x in the first side
and one y in the second. Then x,y have opposite projections and

    c(x)+c(y) > 1.12169.

Indeed equal directed projections could give at most one
descending side. For opposite projections both drops are
c(x)+c(y)−1, since heights at a side sum to one. Use the
sum bound (1) below. Eight different active blockers are needed
for strength, since a blocker of options at two different slots
of h⊥ would have to be h.

## 1. Pay only when an anchor is selected

Use the random row and azimuth of 101zh §2, initially retaining
only the selected anchors. Each untouched triple fails with
probability at most (P−L)/P. A horizontal h is activated if
one of its anchor neighbours was selected. At an inactive h
retain no side choices, giving h one. At an active h give h
zero and keep all the preliminary side choices, including the
enlargements in 101zh §3. These choices do not activate any
other horizontal since an active ray has at most one horizontal
neighbour. They have strictly positive dot products with the
originally selected anchors and each other. Indeed the original
angular choices do, and a height added by enlargement has sum
greater than one with every original positive-width height and
every other added height.

A side now needs attention only if its horizontal is active
and neither option was selected. By monotonicity of the widths
every activating anchor is then a trigger. The probability of
this event is at most C(S)/P where

    C(S) = min(P−B, H δ(S)).

The first term bounds the entire pair gap. For the second,
in each direction the triggering intervals are nested and the
interval at the option is concentric. The difference of their
average widths is bounded by H times the drop, divided by P.
In particular C(S) is zero on every nondescending side.

With t untouched triples we therefore need

    tL − (t−1)P ≤ Σ_S C(S).                                      (1)

Here are the relevant numbers of 101zh.

    P−B = 13789366293892,      H = 85066184569716,
    6L−5P = 20705015432662,    (6L−5P)/(P−B) > 1.501,
    (6L−5P)/H > 0.24339,       (6L−5P−(P−B))/H > 0.08129,
    (7L−6P)/(P−B) > 0.543.

This gives the numerical assertions.

## 2. Repairs on a subset of the descending sides

Take at most three descending sides that are not strong.
On each use the repair of 101zh §3 on its free gap, retaining
the repair only at an activated horizontal. The loss of each
of these sides can be charged at (P−B)/(2P). Indeed the
blocked gaps in the proof there already include the losses
arising from activation, and every conflict of two retained
repairs is included in the original free-gap conflict count.
Deactivation can only remove failures. This proves the claims
about strength by the strict ratios above.

## 3. A trigger must allow the four blockers

Here is a finer test when just two sides descend at t = 6.
Fix one of them, S. For a trigger y, restrict the blockers z
in the strength test to those satisfying both conditions.

1. The oriented dot product y·z is positive.
2. Either z is an anchor, or z is a choice on some side at a
   horizontal k with an anchor neighbour y′ for which y·y′ and
   z·y′ are both positive.

These are necessary for a blocker retained in §1 when y is
selected. Call a trigger admissible if S is strong even with
these restrictions. Write δ₊(S) for its drop as before, now
using only admissible triggers. Then

    δ₊(S) ≥ [2(6L−5P) − 3(P−B)] / H > 0.00049.                  (2)

In particular **one trigger works for all four blockers**.
The second restriction can discard blockers that would require
an incompatible anchor at their own horizontal.

To prove (2), repair only S. In its failure event, if some
selected trigger is not admissible, use the first such trigger
in a fixed order and a fixed free flank for this trigger.
Reflection across the projection line preserves both the
pair gap event and the entire set of selected triggers. It
interchanges the two gaps. Thus at least half the measure of
these events is repaired. The one-gap proof in 101zh §3
applies because all other retained choices are preliminary.
No other repair is being used. The remaining events with only
admissible triggers have probability at most H δ₊(S)/P by §1.

Consequently S can be charged at most

    [C(S)+H δ₊(S)] / (2P).

Using (P−B)/P for the other descending side proves (2).
