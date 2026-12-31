# One repair per mate on twenty-five rays

Use exactly ten geometric bases on a union of 25 real rays
in dimension three. Require one selection per basis and
at most one on every perpendicular pair. Suppose u must
be selected.

By [056bp5](056bp5-two-wings-at-most.md) u occurs at
most twice. Every neighbour occurs just once by
[027c](../zero-arcs/027c-nine-required.md), since selecting
it would give u zero. If u occurs once, delete its basis.
By [056bz](056bz-nine-on-twenty-two.md) on the other
22 rays we could prescribe one of its mates at one and
restore that basis. So u occurs twice.

Call the two bases containing u wings, their four other
rays mates, and the remaining eight bases rows. The
rows use twenty distinct rays. A row slot perpendicular to
a mate v is an anchor at v. Write d(v) for the number of
these slots, counting repeats separately. We have
1 ≤ d(v) ≤ 5 by
[056bp6](056bp6-two-wing-budgets.md). Every ray anchored
at any mate occurs at most twice by
[056bp10](056bp10-no-threefold-horizontal.md), applied
after deleting the wing through that mate.

**Theorem, hand deduction.** Prescribe any mate v at one
and omit its wing. There remain nine bases, with 1+d(v)
binary pairs after removing slots perpendicular to v.
One pair consists of the two mates in the other wing.
The others each come from a row anchored at v.
Count distinct active contacts m between the nine bases
as in [056ae](056ae-blockers-on-both-sides.md). Then

    m ≤ 28 − d(v).

Consequently **at most one pair can need a repair**.
Orient the active rays towards v. In every other pair,
each endpoint has blockers on both sides of the plane
of the pair. Even in the exceptional pair there is one
side supporting both endpoints. Here a blocker is a
perpendicular active ray occurring in a basis disjoint
from the one under consideration.

The result still holds if any edges between row rays
which do not belong to a geometric basis are discarded,
provided u is still forced to one. The bases and all
anchors are kept. This gives a version of
056bp6 §2 without its upper bound on the number of
retained contacts.

## 1. Counting pairs of rows

Two disjoint bases have at most one contact, by uniqueness
of the common perpendicular. For a pair of rows containing
a contact in this way, call this a witness for that
contact. Distinct row pairs may witness the same contact.

Of the 28 pairs of rows at least four intersect, since
there are four excess occurrences. Each of the 24 row
slots needs a retained contact witnessed by a disjoint
row. This is 056bp6 §2. For clarity, after the discards
one may separate the slots by
[056al §1](056al-splitting-repeated-slots.md), applying
its argument only to the retained edges and using u zero.
Indeed the bipartite graph joining rows to repeated rays
is a forest. Any cycle would use at most four repeated rays.
Two would identify bases, three would identify all three
bases with the basis of the three repeated rays, and four
would give a forbidden square. If a slot lacks the required
contact, prescribe the opposite mate in its anchoring wing
or any mate if it has no anchor. Omit that wing and the
row of the slot, use 027c on eight bases, and restore the
mate and the slot in the formal problem.

Upon prescribing v at one, all d(v) anchored slots are
removed. Their required witnesses are distinct since two
different rays anchored at v cannot be perpendicular.
Otherwise they form another basis through v.

**Claim.** Beyond these d(v) witnesses at least **two more**
disjoint pairs of rows are lost through removed contacts or
duplicate witnesses.

An extra edge xy between row rays, meaning one outside
all bases, has r(x)r(y) distinct witnesses if retained.
Here r counts row occurrences. Indeed any two bases
containing its respective endpoints must be disjoint or
the common ray would complete a basis on xy. This edge
leaves room to charge r(x)−1 losses for each endpoint x
not anchored at v, in addition to the d(v) losses above.

* With neither endpoint anchored at v there are at least
  r(x)r(y)−1 duplicate witnesses, enough for both charges.
* With y anchored at v all r(x)r(y) witnesses are lost.
  At most r(y) of them were charged for removing anchors,
  leaving at least r(x)−1 for x.

Take the incidence forest above and delete row vertices
incident to just one repeated ray, as well as empty rows.
If any nontrivial component remains it has two leaves,
both repeated rays. Otherwise all repeated rays are isolated.
Each leaf or isolated repeated ray x must have an extra
edge to a row ray. Indeed take x in its one row containing
another repeated ray, or any of its rows if isolated.
A blocker across a disjoint row cannot be a mate of x.
Any row containing a mate from the first row already
intersects that row. In every other row of x its mates
occur only there, so again have no occurrence disjoint
from the chosen row.

With all repeated rays isolated, those not anchored at v
give at least two losses by the extra-edge count. Indeed
the four excess occurrences include at most two at v,
since d(v) ≤ 5 and all anchors have multiplicity at most two.

Otherwise take two leaves in a nontrivial component.
For each such x not anchored at v, charge one loss as
above. If x is anchored at v, take a repeated ray z
sharing its unique nonsingleton row. Use x's extra edge
for the initial witnesses at all occurrences of x. We
then have one additional lost witness on xz by taking
another row of x and another of z. They are disjoint by
the forest property. This is separate from all charges
on extra edges. It cannot be used for both leaves since
two rays anchored at v cannot be mates. This proves
the claim.

## 2. Paying for the other wing

Let w be either mate in the other wing and h its number
of **distinct** anchored rays. They contribute h contacts
at w in the residual nine bases. For each of these h rays
choose a row containing it. These rows are disjoint.
Indeed a common ray would give a second common
perpendicular of their two anchors. Neither anchor can
occur in both rows since a row has at most one anchor per
wing.

Any contact between these rows avoids both anchors.
The anchors cannot be perpendicular, and if an anchor
were perpendicular to a mate of another anchor that
mate would equal w. Thus all such contacts join the
**binary pairs spanning w** obtained by dropping the
anchors. By
[027b](../zero-arcs/027b-eight-contexts.md) their contact
graph has no four-clique. There are at most ⌊h²/3⌋ edges,
as in 056ae. Since h ≤ 5 this leaves at least h−3 pairs
of disjoint rows with **no contact at all**. These losses
are additional to §1. The two mates use disjoint lists
of rows, again because there is at most one anchor per
wing per row.

The two mates therefore contribute at most six in total
after paying for missing row contacts. This gives

    m ≤ 28 − 4 − d(v) − 2 + 6 = 28 − d(v).

## 3. Repairs

Two available repairs, including opposite sides of the
same pair, would require at least the following m by
056ae §1 and
[056by §2](056by-six-pairs-in-two-planes.md) for d = 5.
The latter argument counts distinct contacts and also
works at opposite sides of one pair, when the two gaps
are disjoint.

| d(v) | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Two repairs require | 30 | 29 | 27 | 25 | 27 |
| Upper bound | 27 | 26 | 25 | 24 | 23 |

This proves the assertion. For example, each wing now
uses at least three directed positions by the change of
pole in 056bp6 §2. If either mate in a wing has just
one distinct anchor, both prescriptions in the other
wing use their one possible repair at this wing.
Consequently in every row anchored at either of those
two poles, **both** other slots must have at least two
distinct active blockers at that pole. The distinction
between rays and slots matters here since repeated
blockers give only one side.

### Application to deleting two bases

In a ray-critical KS family of order n with twelve geometric
bases, take two private cubic sources with an ordinary
target u as in
[056bh](056bh-cubic-arrows.md). If their two bases have
n−25 private slots in total, deleting the bases leaves a
ten-basis system of the kind above by 056bh §1. The source
bases are disjoint, since each contains a neighbour of u
and any shared slot would give a second common
perpendicular of the sources. Thus all four prescriptions
at the remaining mates of u satisfy the repair restriction
within those ten bases.
