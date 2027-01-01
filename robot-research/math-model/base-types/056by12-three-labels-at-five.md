# Three coplanar rays can take zero at five occurrences

Let R be the union of nine orthogonal bases of distinct real
rays in dimension three, with no further geometric bases. Require one
selection per basis and at most one on each perpendicular pair.

**Theorem, computer-assisted.** Any three distinct coplanar
members of R of total multiplicity at least **five** can
simultaneously take zero.

For a prescribed pole X outside R call the covered rays
perpendicular to X horizontal. By
[056bp10](056bp10-no-threefold-horizontal.md), if X cannot
be selected, every horizontal occurs once or twice.
By [056am](056am-two-full-triples.md) their total multiplicity
is at most six.

**Consequence.** When X cannot be selected, **at most
one horizontal ray is repeated**. Indeed two repeated
horizontals with no others are impossible by
[056by9](056by9-two-ordinary-rays.md). With one other
horizontal, the present theorem sets all three to zero,
permitting X. With two more, use
[056by13](056by13-four-horizontal-labels.md).
Three or more additional horizontals would exceed six
occurrences.

For example, suppose ten geometric bases force an ordinary
ray u to one. Any neighbour x of u outside the two bases
through u is private by
[056bp11](056bp11-six-untouched-at-a-forced-one.md).
Then **every neighbour of x outside its own basis other than
u is private**. Indeed delete x and use the union of the surviving bases. The remaining
nine geometric bases forbid selection at x, since otherwise
x could be added, forcing u zero and restoring the basis.
The ray u is already the one repeated neighbour permitted
there. Multiplicities outside the deleted basis are unchanged.

## 1. Five pairs, four rows

Assume a counterexample and take X normal to the plane.
It cannot be selected, so X is absent from R by
[027c](../zero-arcs/027c-nine-required.md). Use 056bp10
and [056by11](056by11-three-double-labels.md). The three prescribed labels have multiplicities
2,2,1. No basis can contain two since its third ray would
be X. Leave all slots other than those labels eligible,
**even at an additional horizontal**.

There are ten distinct leaves in the five pairs through
the labels, and four full rows of three slots. By
[056bz](056bz-nine-on-twenty-two.md) there are at least
23 rays in R. The 22 eligible slots therefore have repetition
excess at most two. Apply
[056by8 §1](056by8-threefold-and-another-ray.md) and
[056al §1](056al-splitting-repeated-slots.md) to work with
separate slots. Keep an inclusion-minimal set of contacts
between eligible slots of disjoint original bases preventing
a selection. Each slot needs a contact and each contact a
witness violating it only. Use also the three-base rule of
056by8. Among three bases joined by all three contacts,
at most one base reuses a slot for its two contacts.

Let m count these contacts. Record the side at each
leaf of each blocker, oriented towards X. Such a blocker
is nonhorizontal since a horizontal perpendicular to the
leaf is its label. Each of the 20 demands on a particular
side at a particular leaf can therefore be tested directly.
An available repair at a pair on a given side means either
of its leaves has a missing demand on that side. At most
two pairs can have repairs by
[056ae](056ae-blockers-on-both-sides.md), as in 056by8.
Thus at most four demands are missing. Use any zero, one
or two repairs in
[056by10](056by10-stronger-shared-gaps.md). The following
costs apply to formal slots in the same way as in 056by9.

| Repairs used | Minimum m |
|---|---:|
| None | 6 |
| One at a double label | 17 |
| One at the single label | 20 |
| Two anywhere | 29 |
| Two on the same side of one double label | 32 |
| Two including one at the single label | 32 |

The computation is the better of the two lower bounds
in 056by10 for the indicated placements. For example
with two on the same side the remaining counts in the
six gap unions are 0,2,2,2,1,1.

## 2. Three directions and two-label orders

Follow [056by11 §§2–3](056by11-three-double-labels.md)
for acute and obtuse circular orders. In the acute order
put the singleton in the middle or at the last extreme.
In the obtuse order use the last group by cyclic symmetry.
Write Uᵢ for the oriented horizontal direction in each
pair plane and Vᵢ for its counterclockwise quarter turn,
the label. Use X+tUᵢ and X−Uᵢ/t as leaves, ordered by
increasing t. Pad the singleton group with a fictitious
second pair with larger parameter. Give it no hits or
cross contacts. It is used only for order comparisons
and for a spare bit in the array of binary assignments.

Use the same 20 possible cross grids between each two
groups as in 056by11, rejecting any contact at the
fictitious pair. Use the same symmetries preserving the
singleton group. For the simultaneous reversal at this
group interchange just the two actual leaf signs.
Generate the row hits with the same side, cell and
witness tests as in 056by11.

Keep in addition a set of possible comparisons between
each two groups as in
[056by8 §2](056by8-threefold-and-another-ray.md). Start
with the 2+2 version of
[four_pair_orders.hpp](four_pair_orders.hpp) and keep both
orientations. Use the turn from Uᵢ to Uⱼ in (0,180°).
Put ε = 1 for the acute order and −1 for the obtuse.
For that table the two directions are Uᵢ and ε Uⱼ.
The corresponding representatives of the labels in
[056by4 §2](056by4-five-pairs-on-two-labels.md) point
along ε Vᵢ and −Vⱼ. Change the signs accordingly.
When ε = −1 the second group also reverses its order
and interchanges the signs of its leaves.

Each comparison table uses the scaled integer exponents
in 0,…,18 of 056by8. Require that its equalities are
exactly the retained cross contacts for those two groups.
Indeed the fictitious parameter can be chosen to avoid
any incidental equality. Then break other unneeded
equalities as in 056by4. This is done separately for each
two-label comparison. For each full row restrict to tables
allowing its hits at the two labels, requiring the same
placement on the slots up to permuting them. This uses
the double-hit and free-slot tests of 056by4 §2. Keep the
intersection over all four rows nonempty for each of the
three comparisons.

The cell tests projecting towards X still work with an
extra horizontal. Tilt the projection pole a little to
make every slot nonhorizontal, retaining all original
positive heights. Orient slots towards the tilted pole,
which merely chooses the sign for originally horizontal
slots. Every hit had strictly signed components in its
required quadrants, so these conditions persist using
nearby copies of the original Uᵢ and Vᵢ as reference
directions in the new plane. Now all orthogonal slots
project with separation strictly greater than 90°.
Choose the reference directions and the pole generically
to avoid cell boundaries. At coincident reference
directions take a small perturbation into the acute
order as in 056by11. Only cell tests use this tilt.

## 3. Combining four rows

First enumerate the cross contacts and all rows eligible
with each such diagram. For each of the 32 assignments
to the five actual pairs respecting the cross contacts,
some row must have at most one choice remaining. Otherwise
the four-row lemma of
[041d §1](../matching/041d-five-loose-bases.md) applies as in
[056bt2 §1](056bt2-five-base-volume.md). If there is only
one row with a single choice and the other three are
full, choose its slot and use the same lemma on three
rows. Thus this too is impossible.

For at most one available repair, choose the exceptional
pair and side and require the other 18 demands.
With no repair count only the first such case. For two
or more repairs require the total number of hits to be
at least 23 minus the number of cross contacts, since
there are at most six contacts among rows. Use the
stronger bound in §1 for the indicated placements even
with more than two available repairs.

In either branch keep a list of obligations. Each of
the binary assignments above needs some row with at
most one choice. In the first branch add the required
side demands. Choose an unmet obligation and branch
over eligible rows supplying it. Exclude earlier sibling
choices in later branches, allowing repetition of the
current row. With no remaining obligation take arbitrary
eligible rows in sorted order. Use bit sets for lists
of eligible rows and their intersections at the final
choice. A remaining row can add at most five hits or
five demands. At a quadruple require all witnesses for
cross contacts and hits to remain possible.

## 4. Contacts among rows and final geometry

Use the 81 ways of choosing one slot per row as in 056by4 §4.
A tuple is live if it extends to the five binary pairs.
Use at most one contact per pair of rows and branch on
a shortest list of contacts cutting a live tuple. Maintain
necessity of all earlier contacts between rows. At a cover
require each hit and cross contact to retain its witness,
each slot to have a contact and m to reach the required
bound. Use the three-base rule throughout.

For each proposed contact between rows apply the local sign
test of [056by7 §3](056by7-frame-signs.md). As in 056by8
apply it separately in the projection towards each of
the labels. Every slot of a row with at least one hit at
that label has nonzero component along the label. Indeed
the slot making the hit does, and a mate perpendicular to
the label would have to be the very leaf hit. No slot can
equal the label. Orient all three towards the label for this
test. With two hits the directions are three steps apart
in the order of eight directions. If the hits are at
positions a and a+3, the third direction lies strictly
between a+5 and a+6 modulo eight. This follows by requiring
separations strictly greater than 90° from both. With one
hit check the possible directions of unknown slots using
just the separation from this hit. As in 056by8 use doubled
codes, even for known directions and odd for open gaps.
Repeat the local sign test at the tilted X with three open
cells per quadrant, considering all the row triples of
cells allowed in §2.

At a cover also require the degree bounds at leaves and
hitting slots of [056by4 §4](056by4-five-pairs-on-two-labels.md).
Add one to the contact degree at a double label leaf.
These adjusted degrees are at most six and their sum on
a contact is at most eight. Indeed there is no triangle
of contacts. Use the original X for these bounds.

For the sign test of 056by7 use all nine bases, including
the original labels, and X. Keep projections oriented
towards the tilted pole as in §2. Use the following initial
data and the same propagation as in 056by8 §4.

* Products of slots with X may receive a positive sign
  even at an actual zero. Signs between two labels are
  given by the acute or obtuse order, allowing the acute
  sign at a zero. For a leaf the sign at a different
  label is the sign of the projected slope times the
  sign of the sine of the turn from the other group to
  the group of the leaf.
* Within one group, leaves on the same side have positive
  product. A positive leaf followed by a negative leaf
  has negative product exactly when its parameter exceeds
  that of the negative leaf. Between two groups impose
  the sign only if fixed across every remaining comparison
  table. These signs use 056by8 §4 and again allow either
  sign at a zero. The choice of orders in §2 may be made
  preserving all strict leaf-product signs.
* The frame consisting of the positive leaf, negative leaf
  and Vᵢ in that order is negatively oriented. For a row
  use its orientation if forced by its possible cell
  triples at the tilted X. Each hit fixes the product
  sign of its slot with the corresponding label. If two
  slots have hits at one label, use (3) of 056by7 with
  the label as pole. For the direction codes there, the
  projected plane has ordered axes X,Uᵢ whose cross
  product is Vᵢ. Thus the product of the two hit signs
  times the area sign in the directed order gives the
  area sign with the global slot orientations.

Use the contact, path and orthant rules of 056by7 as in
056by8. The listed-edge paths are valid since any outside
neighbour at a slot is distinct from the other two slots
of its frame. For shared labels this uses the distinct
leaves through the label and the fact that X is absent.
If a full row hits any leaf at a particular label, its
three slots are distinct from every leaf at that label,
by the nonzero components along the label. Slots from
two bases joined by a retained contact are also distinct.

At any square try both possible opposite identifications
as in 056by8. The square routine forbids merging the pole
or a label, two leaves, two slots from the same frame
or slots from frames with a retained contact. It can allow
other merges even if the sign test used more distinctions.
At most two identifications are allowed. Use
[squared-cosine intervals](../squared_intervals.hpp) on
the resulting graph, allowing any further coincidences
at nonadjacent vertices. Cache by equality of the complete
adjacency matrix after reordering.

## 5. Check

Run the [program](two_pairs_and_one.cpp) here with
assertions enabled. It also uses
[four_pair_orders.hpp](four_pair_orders.hpp) and
[squared_intervals.hpp](../squared_intervals.hpp).

    g++ -std=c++17 -O3 -march=native two_pairs_and_one.cpp -o /tmp/five-pairs
    /tmp/five-pairs

For a partitioned run give the shape number or zero
for all three, and an inclusive range of cross counts c.
For example, the following cover all cases since the
three grids have at most 3,2,2 contacts by 056by §1.

    /tmp/five-pairs 0 0 4
    /tmp/five-pairs 0 5 7

The output columns after shape and c are the numbers of
canonical cross diagrams, retained rows summed over
diagrams, diagrams reaching combination, visits at three
rows, quadruples, quadruples passing the witness test,
search nodes on contacts among rows, covers reaching the
contact minimum with all slots incident, those retaining
all witnesses, those passing the degree bounds, those
passing signs, graphs after square reductions, interval
tests after caching, tests needing more than depth one,
and unresolved graphs. The cache restarts for each shape
and count. Use depths 1,8,34,64 followed by 128 with
an increased limit of ten million split tests. The
calculation used the last test separately on the graphs
printed by the first four, then incorporated that identical
test into the program.

| Shape | Crosses | Diagrams | Witness covers | Signs | Fresh interval tests | Past depth one | Past depth 64 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | 938 | 0 | 0 | 0 | 0 |
| 1 | 1 | 5 | 12325 | 273 | 177 | 47 | 0 |
| 1 | 2 | 27 | 257038 | 4947 | 2832 | 732 | 0 |
| 1 | 3 | 54 | 1075083 | 13675 | 9572 | 2012 | 0 |
| 1 | 4 | 47 | 1686973 | 19178 | 9054 | 1286 | 0 |
| 1 | 5 | 12 | 528222 | 0 | 0 | 0 | 0 |
| 1 | 6 | 1 | 0 | 0 | 0 | 0 | 0 |
| 1 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 0 | 1 | 489 | 2 | 1 | 1 | 0 |
| 2 | 1 | 8 | 14480 | 190 | 185 | 56 | 0 |
| 2 | 2 | 48 | 416187 | 5077 | 3849 | 1111 | 0 |
| 2 | 3 | 101 | 2494297 | 23924 | 18797 | 4531 | 0 |
| 2 | 4 | 86 | 4502681 | 44555 | 26890 | 3269 | 0 |
| 2 | 5 | 20 | 1061647 | 10584 | 5335 | 325 | 0 |
| 2 | 6 | 2 | 0 | 0 | 0 | 0 | 0 |
| 2 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| 3 | 0 | 1 | 1126 | 4 | 1 | 1 | 0 |
| 3 | 1 | 5 | 25027 | 820 | 483 | 157 | 0 |
| 3 | 2 | 27 | 666565 | 24459 | 15197 | 4914 | 0 |
| 3 | 3 | 58 | 4601421 | 239304 | 154844 | 40223 | 1 |
| 3 | 4 | 60 | 12055190 | 1107032 | 475938 | 82331 | 2 |
| 3 | 5 | 23 | 5880960 | 1117447 | 348270 | 26324 | 0 |
| 3 | 6 | 4 | 1077570 | 355256 | 47431 | 916 | 0 |
| 3 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |

Over the 591 diagrams there were 36,358,219 covers retaining
all witnesses and 2,966,727 passing signs. Of 1,118,856
interval tests after caching, 168,236 needed more than depth
one. Exactly three graphs survived depth 64. **All three are
excluded at depth 128**, rechecked separately with the stated
limit. The main runs took about ten CPU hours together.
