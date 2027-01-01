# Six bases on a prescribed arc cannot start with a forced choice

**Theorem, computer-assisted.** Prescribe a finite set S of real
rays in dimension three lying on one closed projective arc of width
w < π/2. Suppose

    p = cos w ≥ 369/500 = 0.738.

Take six required orthogonal triples with all perpendicularities
imposed. If some unmet triple has at most one slot compatible with
S, then S extends to an independent selection meeting all six.
This also holds when some triple already meets S.

This separates forced choices from the selection
problem on two or three available slots per triple at this angle.
The bound has a little slack at the sharp two-terminal threshold
p₆ = 0.738041283… of
[088j](../selection-diameter/088j-sharp-six-base-overlap.md).

## 1. Possible sequences

Write A,B for unit representatives of the endpoints, with
A·B = p. For a slot z use q(z) = (A·z)(B·z) with z unit.

There are two simple constraints for deleting slots.

* If a triple has two slots blocked by S, its remaining slot z
  has q(z) ≥ p. Indeed, let x,y be causes in S, one blocking
  each slot. Expansion in that triple gives
  (x·z)(y·z) = x·y. In nonnegative combinations of A,B, the two
  diagonal terms in (x·z)(y·z)−x·y are nonpositive and the
  coefficient of q(z)−p is positive. The causes are distinct,
  as otherwise their ray already meets the triple.
* If just one specified slot is blocked by S, the other pair
  spans (1−t)A+t B for some 0 ≤ t ≤ 1.

Suppose S fails to extend. By
[101za](101za-the-five-base-arc-bound.md) the six triples must
be distinct and none meets S. Repeatedly select a sole available
slot, removing met triples and forbidding all perpendicular slots.

### A totally blocked triple

Trace the causes of the three blocked slots, retaining one earlier
cause per slot. Do the same for the two eliminated slots of every
forced triple used in this derivation. All six triples must occur,
or the same choices would be forced by at most five triples.
Thus there are five forced choices before the final triple, and
the last forced output is one of its causes.

Number the first five outputs 1 through 5. Take as a sixth
output the final slot perpendicular to 5. For each of these
six outputs retain its two earlier causes, writing 0 for any
cause in S. A positive cause can occur only once in each row.
Erase the terminal-blocked slots of every triple, obtaining

* a singleton z with q(z) ≥ p for row 00,
* a pair with a source on the arc for a row containing one zero,
* a full triple for a row with no zero.

For every positive cause preserve the corresponding perpendicular
pair between the earlier output and the slot it eliminated.
Preserve the perpendicularity of outputs 5 and 6. The code
allows further equalities or perpendicularities across triples.

Use [terminals.py](../zero-arcs/terminals.py) at depth five.
The two distinct terminal labels available in each row before
erasing them suffice, since we only keep the number of zeros
in the row. Occurrences in different rows need not mean the same
prescribed ray. The last row before deleting cause 5 has three
causes. At most two are terminal, since a triple entirely blocked
by S would already be an obstruction by itself.

Up to relabelling this gives **310** diagrams. Each pair of
contexts has at most one recorded edge between them. So for
each slot it suffices to record the other context labels reached
by its edges. Compare these lists as unordered within each
context and minimise over renumberings of contexts, first sorting
by the multiset of lengths of the lists in each context.

### Exactly one force

If propagation stops without a blocked triple there must be
at least five unmet triples by
[027e §1](../zero-arcs/027e-propagating-margins.md#1-four-contexts-with-two-available-rays-apiece-suffice).
Thus just one choice C was forced. Represent it by a singleton
with q(C) ≥ p. Use the 24 obstruction patterns of
[027g §2](../zero-arcs/027g-five-contexts.md#2-five-contexts-at-least-two-available-per-triple)
for the remaining five contexts.

For a pair whose missing slot was blocked by S use a source on
the arc. For each other pair restore the missing slot and its
perpendicularity to C. There must be at least one such restoration,
since otherwise S alone would forbid every slot deleted on the last
five triples, contrary to 101za. Two restored pairs cannot share
an available ray. Their respective other members would both have
the direction of C projected perpendicular to that shared ray.
This projection is nonzero since C met neither triple. Thus the
two original triples would be the same.

This gives **493** diagrams. Again unrequired identifications are
irrelevant to the necessary equations.

## 2. Projection inequalities

Use the projection variables of 088j §3 with X₀ = A, X₁ = B.
Write Yᵢⱼ for the projection of Xᵢ onto slot j. Occasionally take
also X₂ = Y₀ᵥ at a designated vertex v. Eliminate the vector
equations first. The three projections on each triangle of
required edges sum to the pole. X₂ projects to itself on v
and to zero at every neighbour of v.

Use scalar zeros

    (Yᵢⱼ−Xᵢ)·Yₖⱼ,      Yᵢᵤ·Yₖᵥ on edges uv,
    |X₀|²−|X₁|²,

in the same order as in 088j §3. The extra inequalities are
especially simple in these variables.

* Each singleton z gives Y₀z·Y₁z − X₀·X₁ ≥ 0 because the
  two projections are onto the same line.
* For each pair u,v let Rᵢ = Xᵢ−Yᵢᵤ−Yᵢᵥ and
  R(t) = (1−t)R₀+t R₁. If the assigned source is in [l,h]
  then −R(l)·R(h) ≥ 0. Indeed some R(t) vanishes there.

Start with

    (369/500)(|X₀|²+|X₁|²) − 2X₀·X₁.

Take a positive multiple, add arbitrary multiples of scalar
zeros and subtract nonnegative multiples of the inequalities.
A positive definite matrix for the resulting scalar form on the
remaining variables, applied one coordinate at a time, contradicts
p ≥ 369/500.

## 3. Checking every case

The [verifier](check_six_forced.py) regenerates both lists and
checks [integer certificates](six_forced.txt.xz) for all 803
diagrams. The certificate is a sequence of trees in prefix order.
Each line starts with one letter.

* P gives the name and the vertex v or −1 for two poles.
* S at the root restricts one source to [0,1/2], valid by
  exchanging A,B. The third pole, if used, is defined after
  choosing this orientation.
* B gives a pair index and a rational subdivision parameter as
  numerator and denominator. Take the two closed subintervals
  of the current source interval.
* W is exactly the four-way split of 088j §3 for two projections
  onto one line. The line can be a vertex or the common normal
  of an edge. With the two specified linear combinations P,Q,
  one of ±P·Q−|P|², ±P·Q−|Q|² is nonnegative by collinearity.
* L gives the scale of the starting form and the weights for the
  zeros, singletons, pairs and W branches in that order. The
  pair inequalities use the current subintervals. Each W form is
  divided by the square of the maximum absolute coefficient of
  its two specified linear combinations.

Weights are found numerically, then checked by integer elimination
after clearing denominators. Use Python 3.10+ and assertions
enabled, from this directory.

    python3 -B check_six_forced.py

| Case | Diagrams | S | B | W | L |
|---|---:|---:|---:|---:|---:|
| Total blockage | 310 | 98 | 65 | 0 | 375 |
| Exactly one force | 493 | 252 | 357 | 156 | 1,318 |

Only the one-force diagram with pattern 23 of 027g and its
first pair restored uses three test vectors.
