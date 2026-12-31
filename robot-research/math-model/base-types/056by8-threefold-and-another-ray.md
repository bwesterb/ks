# With nine geometric bases, a threefold and any second ray can both take zero

Use distinct real rays in dimension three. Require one
selection per geometric basis and forbid selecting perpendicular
pairs. Write R for the union of the bases.

**Theorem, computer-assisted.** Suppose there are exactly
nine geometric bases. If A occurs in at least three bases
and B is any other covered ray, there is a colouring giving
zero to both A and B.

Consequently, if prescribing a pole X at one is impossible
and a threefold ray lies in X⊥, there are **two or three
other covered rays in X⊥, all of multiplicity one**.
Indeed X is absent from R and there are at most six
horizontal occurrences by
[056am](056am-two-full-triples.md). By
[056bo](056bo-four-pairs.md) and
[056by5](056by5-another-label.md) the threefold is the
only possible repeated horizontal. If there are fewer
than two others, the theorem gives zero on every covered
horizontal, allowing X. Here prescribing X imposes its
perpendicularities without adding any basis.

The geometric assumption is used twice, for a lower
bound on the number of rays and to rule out triangles
of contacts. The earlier theorem for **listed** bases,
[056by4](056by4-five-pairs-on-two-labels.md), still
applies at a total of five occurrences.

## 1. Four binary pairs

Suppose no colouring gives A,B zero. Let X be their common
perpendicular. By 056by4 and
[027c](../zero-arcs/027c-nine-required.md), X is absent
from R and cannot be selected, A occurs three times and
B once. In particular A,B do not lie in a common basis.

Use the terminology of 056by4. The bases through A or B
form four pairs of leaves, called binary pairs after
giving A,B zero. The other five bases give rows of three
slots each. Keep all their slots even if perpendicular to
X. There are 23 eligible slots. The eight leaves are
distinct since a common leaf at A and B would be X.

By [056bz](056bz-nine-on-twenty-two.md) there are at least
23 rays in R. Thus the eligible slots represent at least
21 rays, with repetition excess at most two. The eligible
incidence graph has no cycle with an odd number of contexts,
since such a cycle would need at least three different
repetitions. Split repeated slots by
[056al §1](056al-splitting-repeated-slots.md) and retain
an inclusion-minimal set of contacts keeping selection
impossible. Here a contact is a perpendicularity between
slots of disjoint original bases.

Every eligible slot needs a contact, and every contact
needs a witness violating only that contact. The first
claim uses 027c on the eight other bases, as in 056by4.
Write m for the number of retained contacts. Call a contact
between two pairs a cross contact and a contact between a
pair and a row a hit.

**Three bases.** If three original bases have a retained
contact on each of their three base pairs, at most **one**
of the three bases may use the same slot for both contacts.

Indeed all three bases are disjoint. If exactly two use the
same slot twice, the four rays involved give a square. If
all three do, the three slots form a geometric basis. This
must be one of the nine and cannot be any of the three
original bases, since they are disjoint. So all three slots
repeat, exceeding the bound. This proves the claim and
also excludes any triangle containing a contact in the
formal graph of bases and retained contacts. A triangle
with two contacts and one edge inside a basis would require
two contacts between the same two bases, or at a repeated
label would require a contact at a label. Neither is possible.

## 2. Ordering the leaf parameters and generating rows

Use exactly the tests of 056by4 §§2–3, with three pairs at
A and one at B. Thus write the leaves as X+tU and X−U/t at
A, and likewise using V at B, with p = U·V in [0,1).
A and B point respectively along V−pU and U−pV.
At p = 0 use the small positive perturbation of
056by5 §2, preserving the strict tests and every
nonzero leaf-product sign. For p > 0 preserve any
strict leaf comparisons as well when breaking accidental
equalities. This changes only the finite order tests.

For the four exponents after taking logarithms one may
again scale by five, tighten strict differences by one
and translate to minimum zero. Three edges of length at
least −6 after the source on a shortest simple path give
a maximum of 18. There are **14** comparison tables up to
simultaneous reversal. The digits and integer slope units
are as in 056by4 §5. In particular each odd digit gives
one retained cross contact.

For each table generate the possible three-slot rows.
As in 056by4, use directed projections around each label.
A row may hit at most one leaf in each pair and each slot
may hit at most one leaf through each label. Forbid even a
single slot hitting two leaves joined by a cross contact
by §1. A row hitting all three pairs at A is determined
by its codes, so cannot be used twice with these codes.

Use the repair counts of
[056by6](056by6-common-azimuths.md), which apply even
with extra horizontal variables, and
[056ae](056ae-blockers-on-both-sides.md). For each pair
record which sides occur at each leaf among the cross
contacts and hits. A pair admits a repair on a given
side if that side is missing at either leaf.

* All leaves need blockers. At most two pairs can admit
  repairs.
* With no repairs require m ≥ 12. With one available
  repair require m ≥ 20 at A or m ≥ 24 at B.
* With at least two repairs, the only possibility is one
  on each side at A. Require m ≥ 28.

Generate five rows by the side-demand branching of
056by4 §3, retaining only the first matching demand.
For the alternative with at least two repairs first
require at least 18 cross contacts and hits combined,
since at most ten contacts can join rows. During row
generation keep the witness tests of 056by4.

## 3. Five rows

Try all sixteen choices on the pairs respecting the cross
contacts. A chosen leaf removes the slots it hits. For this
step call a row offering exactly two remaining slots binary.

* Whenever every row still offers at least two slots,
  at least three rows must be binary. Every offered slot
  must hit some offered slot of a different binary row.
  Otherwise fixing it leaves four rows with at least two
  choices each, which always extend by
  [041d §1](../matching/041d-five-loose-bases.md). The
  bound of three binary rows follows by applying this to
  the three slots of a full row.
* If exactly three rows are binary in this situation,
  [056bt2 §1](056bt2-five-base-volume.md) forces all
  nine contacts involving a binary row. In particular
  each of the three removed slots has **no contact to
  another row**. Each must therefore remain removed
  under every pair choice leaving at least two slots
  per row. Otherwise it can be selected and the other
  four rows filled. Thus all choices with exactly three
  binary rows and two full rows remove the same three
  slots.
* If one row offers a single slot and the four others
  offer at least two each, that single slot must hit
  an offered slot in a binary row. This again uses
  the four-base lemma.

All of these tests are for formal slots. The four-base
and five-base arguments apply directly as explained in
056bt2 §1. Store the contact requirements above, plus
one for each row slot with no hit.

Use the search of 056by4 §4 with 243 tuples and 90
possible contacts between the rows. A live tuple extends
across the pairs. For each cross contact and hit store
tuples which would extend in its absence while violating
it. A further contact must cut a live tuple and leave a
witness for every previous contact. Branch on a shortest
list cutting a live tuple or meeting an outstanding
contact requirement. At most one contact may join any
two rows. If the bound on m forces a contact on every
remaining available pair of rows, one may also branch
on such a pair.

Use the three-base restriction of §1 as contacts are
added. Also use the bounds on K in 056by4 §4, with
two added at A leaves and none at B leaves. Thus at
leaves and hit slots require K ≤ 6 and on contacts
between them require the sum ≤ 8, since a formal common
neighbour would form a triangle.

## 4. Signs and final geometry

First filter possible contacts between rows in the directed
projection around either label. Use the same doubled
direction codes as in 056by4 §4. When a row has a hit at
the label, every slot in that row has nonzero component
along the label and nonzero projection perpendicular to it.
As in that proof, unknown directions must have separation
greater than a quarter turn from the known directions.
With two hits, enumerate the possible codes of the third
projection together with the other two. It cannot be
collinear with either, since then the remaining slot
would have zero component along the label.

Use the local sign test of
[056by7 §3](056by7-frame-signs.md). A determinant sign is
known from cyclic order except for projections in the
same or opposite open gaps, or unspecified projections.
A determinant known zero where a nonzero one is necessary
excludes the contact. Negative inferred dot products need
projected separation strictly greater than 90°. When a
row has no hit at this label all its projection codes are
unspecified, so no sign test involving its directions
is required.

At each cover use 056by7 on the formal graph, retaining
all nine frames and X as the common normal to A,B. Choose
all slots oriented towards X, with an arbitrary orientation
at zero height. Assign the positive sign to their products
with X even at actual zeros. Impose these initial data.

* Each hit fixes the sign at its label. Each leaf in the
  other star has sign given by its own slope. Leaf-to-leaf
  signs come from the exponent order. For opposite slopes
  tᵢ, −1/tⱼ they are negative if tᵢ > tⱼ in one star
  or p tᵢ > tⱼ across stars. At actual zero any sign is
  allowed.
* For each binary pair order the frame by positive leaf,
  negative leaf, label. Choose ambient orientation so the
  A frames have positive determinant. The B frame then
  has negative determinant. Indeed det(X,U,A) is negative
  and det(X,V,B) positive.
* For two hits at the same label in one row use the
  area sign prescribed by the directed codes, correcting
  for both reorientations and the indicated ambient
  orientation. This gives equation (3) of 056by7.

Apply the contact and path equations of 056by7 §§1–2,
then its orthant rule. The code only needs necessary tests.
It reads off constant signs from linear elimination, does
at most eight rounds of propagation through orthants and
checks the new equations again.

For clarity, every path with its central edge inside a
listed frame uses distinct outer rays from the opposite
central ray. Any neighbour of a frame member besides
the other frame members is supplied by a disjoint
contact, another pair through the same label, or X.
For paths across a contact, and for orthant propagation,
only use ray distinctions known from the following rules.

* The labels and X are distinct from each other and all
  slots. Leaves are distinct.
* Different slots in one base are distinct, as are
  any slots in bases joined by a retained contact.
* A row hitting a leaf at a label contains no leaf at
  that label, by the projection observation above.

Finally use the square test of 056by4 §4 with up to two
identifications. Test the resulting graphs by
[squared-cosine intervals](../squared_intervals.hpp).
The cache compares full adjacency matrices after a
permutation and includes the number of vertices. Even
a collision of ordering scores cannot discard
nonisomorphic graphs.

## 5. Reproduction

In this directory run with GCC supporting C++17 and
128-bit integers, keeping assertions enabled.

    g++ -std=c++17 -O3 -march=native four_pair_slots.cpp -o /tmp/four-pair-slots
    /tmp/four-pair-slots

The [driver](four_pair_slots.cpp) uses the [order and
row generator](four_pair_orders.hpp), [search](four_pair_search.hpp)
and [sign tests](four_pair_signs.hpp). Optional first and
last keys restrict the run to an inclusive range.

Each output row gives the order key, generated rows,
five-row trials meeting the side bounds, trials passing
the initial five-row check, search nodes between rows,
covers reaching the sign tests, graph tests before caching,
distinct cache entries, entries going beyond depth one,
and survivors. Depths after one are 2, 4, 8, 16, 24 and 34.

| Cross contacts | Keys | Trials | After five rows | Nodes | Covers | Before cache | Tested | Deeper |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 6 | 2,219,953 | 2,219,953 | 73,926,423 | 2,356,873 | 5,095 | 2,004 | 0 |
| 1 | 6 | 3,678,610 | 3,678,606 | 256,682,871 | 10,950,536 | 157,956 | 89,543 | 47 |
| 2 | 2 | 1,447,838 | 1,447,838 | 280,474,774 | 11,466,161 | 667,879 | 133,869 | 126 |
| All | 14 | 7,346,401 | 7,346,397 | 611,084,068 | 24,773,570 | 830,930 | 225,416 | 173 |

No graph survives. The total check took about eight minutes
on one core here.
