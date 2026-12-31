# Four coplanar rays can take zero at six occurrences

Assume a finite union R of distinct real rays in dimension
three with exactly nine geometric bases, requiring one
selection per basis and at most one on any perpendicular pair.

**Theorem, computer-assisted.** Any four distinct coplanar
members of R of total multiplicity at least **six** can
simultaneously take zero.

In particular, if prescribing a pole X at one is impossible,
at most four distinct covered rays in X⊥ implies at most
**five** occurrences there. This uses
[056by11](056by11-three-double-labels.md) for three rays,
[056by5](056by5-another-label.md) for two and
[056bp10](056bp10-no-threefold-horizontal.md) for one.
Prescribing X adds all its perpendicularities without adding
bases.

For example, suppose a KS family has twelve geometric bases
and X occurs three times. If the remaining bases have six
occurrences of neighbours of X, **at least five different
neighbours** are needed there. Indeed the union of those
bases misses X and has exactly those nine bases. Prescribing
X at one there would restore the three removed bases.

## 1. Six pairs and three rows

Take X normal to the plane. Failure to give the four rays
zero implies failure to prescribe X at one. Thus X lies
outside R by [027c](../zero-arcs/027c-nine-required.md).
The horizontals, meaning rays perpendicular to X, have at
most six occurrences by [056am](056am-two-full-triples.md)
and no threefold by 056bp10. Therefore all horizontals have
been specified, with multiplicities **2,2,1,1**.

Remove them as labels, leaving six binary pairs with twelve
distinct leaves, and three full bases called rows. Of the
21 active slots at least 19 are distinct rays by
[056bz](056bz-nine-on-twenty-two.md). Follow 056by11 §1
and [056al §1](056al-splitting-repeated-slots.md). At most
two repetitions cannot give an eligible incidence cycle,
since a cycle needs three distinct repeated rays. Split
all active occurrences into separate slots. Retain an
inclusion-minimal set of contacts between slots of disjoint
original bases preventing a selection. Every slot needs
a contact and every contact a witness violating only it.
Among three bases joined by all three contacts, at most
one reuses a slot. Indeed two reuses make a square, and
three would require three repeated rays in a geometric
basis.

Write c for the number of cross contacts between pairs.
Call a pair-row contact a hit. For two label groups of
sizes a,b there are at most a+b−1 cross contacts by
[056by §1](056by-six-pairs-in-two-planes.md). Thus the
number m of retained slot contacts satisfies

    c ≤ 3+4·2+1 = 12,          m ≤ c+18+3 ≤ 33.

Require blockers at each leaf on each side of its pair
plane, with rays oriented towards X. Of these 24 demands
at most four can fail. Indeed
[056ae](056ae-blockers-on-both-sides.md) applies to formal
slots as in [056by8](056by8-threefold-and-another-ray.md).
Three deficient pairs require m ≥ 35. Each leaf has a
blocker, so the two possible deficient pairs cost at most
four missing demands.

One missing side at either leaf makes a repair available
at that pair on that side. Use any zero, one or two of the
available repairs. The costs are as follows.

| Repairs used | Minimum m |
|---|---:|
| None | 3 |
| One at a double label | 14 |
| One at a single label | 17 |
| Two anywhere | 27 |
| Two on the same side of one double label | 29 |
| One at a single and one at a double label | 29 |
| Two at single labels | 32 |

Apply [056by10 §1](056by10-stronger-shared-gaps.md) with
eight initial gap counts 2,2,2,2,1,1,1,1 and subtract the
chosen marks in their respective positions. The entry 27
uses the stronger bound 056by §2, including two marked
sides of one pair by 056al §§3–4. These involve the same
two half-gap repairs and need no term for a contact of
the additions if they are at one pair.

## 2. Four horizontal directions

Orient X vertically. Write Uᵢ for the horizontal direction
in a pair plane, Vᵢ for its counterclockwise quarter turn,
the label. Use leaves

    X + t Uᵢ,        X − Uᵢ/t,        t > 0

in order of increasing t within each group. Number the
horizontal directions and their quarter turns by 0 to 15
in circular order. Coinciding directions are separated
slightly for these order tests. Start at a double group
with index zero. Index the four groups by increasing
residue modulo a quarter turn, and take each Uᵢ in the
first half circle. Thus Uᵢ has code

    i + 4 fᵢ,       f₀ = 0,       fᵢ ∈ {0,1}.

If d is the other double group, encode the shape by
8d + f₁ + 2f₂ + 4f₃. Take the smallest key when starting
at either double group and using either direction around
the circle. Reversing Uᵢ interchanges the leaf signs and
reverses the order of the pairs at that group. Use also
simultaneous reversal in choosing a representative of
the cross contacts. Eight keys remain.

Order each two groups by increasing direction code.
Determine whether their turn exceeds 90°. Apply the cross
grids of 056by11 §2, reversing the second direction in the
comparison table for turns exceeding 90°. In the original
orientations a cross contact supplies the positive side
at the first leaf exactly when the second leaf is positive.
It supplies the positive side at the second exactly when
the first is negative.

For each two groups use the 2+2 comparison tables of
[056by8 §2](056by8-threefold-and-another-ray.md), keeping
both orientations. Pad a single group by a second, fictitious
pair with larger t, receiving no hits or contacts. It can
avoid every accidental equality. The table with turn
cosine made positive uses directions Uᵢ, ε Uⱼ and labels
ε Vᵢ, −Vⱼ, where ε is negative for a turn exceeding 90°.
Use exponents scaled by five in 0,…,18 as in 056by8.
The equalities must be exactly the retained cross contacts
in that grid. Remaining equalities can be broken preserving
all strict tests, including nonzero leaf product signs, as
in [056by4 §2](056by4-five-pairs-on-two-labels.md).
For a turn of exactly 90° there are no cross contacts in
that grid. Perturb its cosine to be small with the sign
given by the chosen direction order, preserving all strict
tests. These table choices are made separately for each
two groups.

Reject any square or triangle on leaves with pair edges
and cross contacts. Also use a strict height order. Let
h(p) be the squared cosine to X. For each cross contact
p,q one has

    h(p) < 1−h(q) = h(mate of q).

Indeed X is not in their span since the horizontal parts
are nonparallel. Apply this also with p and q exchanged.
In a double group the positive height decreases with t
and the negative height increases. Reject any directed
cycle among all these comparisons.

## 3. Row combinations

Generate the row hits as in 056by11 §3. A row hits at
most one leaf per pair, and hits at a common label use
different slots. With two hits at a label their projected
indices around that label must differ by three or five
modulo eight. For each two groups restrict their comparison
tables by the row tests of 056by4 §2, including the open
interval condition on the free slot. Keep the intersection
over the three rows nonempty.

Project around X as in 056by11 §3. At a hit the Uᵢ
component has sign opposite the leaf and the Vᵢ component
has the recorded side sign. Each such quadrant now spans
four open cells. Require a choice of cells for the three
slots at pairwise cyclic distances at least four. These
conditions use strict components and strict separations
over 90°, so the tests remain necessary with a slight
perturbation off boundaries, including the coinciding
directions in §2.

Combine rows in two searches.

* With at most one repair there must be 22 fulfilled
  demands. Order rows by the number of new demands they
  supply beyond the cross contacts.
* With two or more repairs there must be at least 24−c
  hits by §1. Order rows by decreasing hit count. In this
  search still require at least 20 fulfilled demands.

Use at most six further hits or demands per remaining
row. Thus c ≥ 2 and the cross contacts must supply at
least four demands. For the second search this follows
from c ≥ 6, since a leaf meets at most one cross neighbour
in each other label group. After the first two rows, in
the first search, if the unmet demands include two
different pair-side marks the third row must cover at
least one chosen demand from those two marks.

At each of the 64 binary assignments respecting the
cross contacts, inspect the choices remaining in each
row. If each row has at least two choices the assignment
extends. The three contacts among rows can remove at
most three of the eight tuples on two choices each.
One singleton, a row with at least two choices and a
full row also extend. Indeed conditioning on the singleton
leaves at least one and two choices respectively, with
at most one conflict between them. Use these tests to
index possible third rows by assignments at which they
must have few or no choices. Require all cross contacts
and hits to retain possible witnesses.

## 4. Final checks

A tuple on the three rows is live if a binary assignment
extends it subject to the cross contacts and hits. Use
at most one contact per pair of rows, each cutting three
of the 27 tuples. Thus at most nine live tuples are
possible. Branch on a shortest list of contacts cutting
a live tuple. Maintain the necessity of earlier contacts
between rows. At a cover require all other witnesses,
each slot incident and m large enough by §1.

Use [056by4 §4](056by4-five-pairs-on-two-labels.md)
at **every** active slot, since every remaining slot
is nonhorizontal. K is the retained contact degree plus
one at a double-group leaf. Require K ≤ 6 and the sum
of K on a contact at most eight. There is no common
neighbour correction by the three-base rule. For this
same reason the two slots in contact cannot both reach
another base by retained contacts.

Use the sign equations of
[056by7](056by7-frame-signs.md) as in 056by8 §4.
The initial signs used here are the following.

* Use positive products with X and the signs of the
  label pairs from the circular order. A label product
  at an actual zero can receive either sign.
* At a leaf the product sign with another label is the
  sign of its slope times the sign of the sine of the
  turn from the other group to its own group. Within
  one group a positive leaf and negative leaf have
  negative product exactly when the former parameter
  is larger. Between groups keep the sign when forced
  by all remaining comparison tables. Allow either
  sign at unretained perpendicularities.
* Each ordered pair frame with label last is negatively
  oriented. Keep the orientation of a row if forced by
  its possible cell triples. Use the sign at each hit
  with its label. For two hits through a label use the
  projected area equation of 056by7 §3. In the plane of
  X,Uᵢ their directed codes determine the area sign
  after orienting both towards Vᵢ. Multiply by their
  two recorded side signs for the original orientation.

Use the contact, path and orthant rules of 056by7. Slots
from bases with a retained contact are distinct. All leaves
are distinct. A row hitting at a label has all three slots
nonorthogonal to that label, by 056by4 §2, hence distinct
from all its leaves. These distinctions also justify paths
across a listed edge, since the outside neighbours at its
ends differ from the other slots of that basis.

In a square try both opposite identifications. Never merge
a label or X, two leaves, two slots in one frame or slots
of bases joined by a retained contact. Allow at most two
merges. Test the resulting graphs by
[squared-cosine intervals](../squared_intervals.hpp)
at depths 1,8,34,64, allowing any further coincidences
at nonadjacent vertices. Cache only by equality of the
full matrix after reordering.

## 5. Reproduction

Run [the program](four_horizontal_labels.cpp) here with
assertions enabled. It also uses
[four_pair_orders.hpp](four_pair_orders.hpp) and
[squared_intervals.hpp](../squared_intervals.hpp).

    g++ -std=c++17 -O3 -march=native four_horizontal_labels.cpp -o /tmp/four-labels
    /tmp/four-labels

An optional argument selects one key. The table counts
initial possible rows, cross diagrams, calls to the final
row-contact search, covers passing witnesses, those passing
degree and three-base tests, then signs, fresh interval
calls after square reductions and caching, calls needing
more than depth one, and unresolved graphs. The complete
run took about 67 CPU minutes.

| Key | Rows | Diagrams | Calls | Covers | Degrees | Signs | Fresh | Deep | Left |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 17505 | 6789 | 157839 | 28437 | 12090 | 15 | 12 | 0 | 0 |
| 9 | 17521 | 6148 | 2764554 | 556445 | 300340 | 54336 | 28182 | 4995 | 0 |
| 10 | 17505 | 5076 | 791995 | 183771 | 96999 | 18227 | 11680 | 2780 | 0 |
| 11 | 17521 | 10988 | 2291276 | 482491 | 259417 | 40150 | 13173 | 3522 | 0 |
| 12 | 17505 | 3480 | 190786 | 31268 | 14666 | 25 | 24 | 3 | 0 |
| 15 | 17521 | 3480 | 22360 | 4598 | 2092 | 8 | 6 | 0 | 0 |
| 16 | 17513 | 6789 | 132364 | 23754 | 10298 | 26 | 24 | 4 | 0 |
| 17 | 17513 | 10988 | 2600984 | 588740 | 317154 | 54965 | 27812 | 5092 | 0 |
