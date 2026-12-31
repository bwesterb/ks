# Three coplanar rays can take zero at six occurrences

Use exactly nine geometric bases on a finite union R of
distinct real rays in dimension three. Require one selection
per basis and at most one on each perpendicular pair.

**Theorem, computer-assisted.** Any three distinct coplanar
members of R of total multiplicity at least **six** can
simultaneously receive zero. In particular three coplanar
ordinary rays can all receive zero.

Equivalently, if selecting a prescribed pole X is impossible,
any three covered rays perpendicular to X have total
multiplicity at most five. Prescribing X adds all its pair
constraints without adding any bases. Indeed failure at X
requires X outside R by [027c](../zero-arcs/027c-nine-required.md).
There are at most six occurrences of horizontals, meaning
rays perpendicular to X, by
[056am](056am-two-full-triples.md). Hence any three of total
multiplicity at least six include all covered horizontals.
By [056by5](056by5-another-label.md), every two of them
have total multiplicity at most four. The only case is
**two pairs through each of three labels**.

In particular, at twelve bases, if a ray X occurs three times
and the other nine bases have six occurrences of neighbours
of X, **at least four different neighbours** are required
in any uncolourable family. Indeed the nine bases on their
union are all the geometric ones there, since X is absent.

## 1. Almost full support on both sides

Drop the three labels. The six pairs have twelve distinct
leaves by uniqueness of the common perpendicular with X.
The remaining three bases are called rows. Of these
twenty-one active slots at least twenty are distinct rays
by [056bz](056bz-nine-on-twenty-two.md).

Apply [056al §1](056al-splitting-repeated-slots.md) as in
[056by8 §1](056by8-threefold-and-another-ray.md). With
at most one repetition the eligible incidence graph has no
cycle. Separate the slots and keep an inclusion-minimal
set of contacts between active slots of disjoint original
bases that prevents selection of one slot in each pair and
row. Each slot needs a contact by 027c and every retained
contact has a witness violating that contact only. Use also
the three-base rule of 056by8. Among three bases with all
three contacts, at most one can reuse a slot for its two
contacts. Two reuses would give a square. Three would give
a geometric basis whose three slots all repeat.

Write m for the number of retained slot contacts. Contacts
between pairs are called cross contacts, and contacts between
a pair and a row are hits. Each pair of label groups has
at most three cross contacts by
[056by §1](056by-six-pairs-in-two-planes.md), also seen in
§2 below. Thus

    m ≤ 9 + 18 + 3 = 30.

Use [056by10](056by10-stronger-shared-gaps.md) on slots.
Two repairs require m ≥ 32. Hence among the 24 demands
for a blocker at a particular leaf on a particular side
of its pair plane, **all missing demands are at one pair
on one side**. At least 22 demands are met. Require m ≥ 20
with any missing demand and m ≥ 9 otherwise.

## 2. Two possible circular orders

Take X as a vertical unit vector. Each horizontal label
has a perpendicular line in the horizontal plane. Orient
the three lines by unit vectors U₀,U₁,U₂. Write Vᵢ for
the counterclockwise quarter turn of Uᵢ, a representative
of its label. Use the sign of the Vᵢ component as the
side at group i, orienting all active rays towards X.

There are two orders to consider.

* **Acute.** If the three projective directions fit in a
  closed quarter circle, orient and order them in that arc.
* **Obtuse.** Otherwise the three projective gaps are all
  less than 90°. With angles 0,b,c in a half circle, use
  0,c,180°+b. All three cyclic gaps now lie strictly between
  90° and 180°. Their residues modulo 90° are in increasing
  order since 0 < c−90° < b < 90°.

With all quarter turns included, number the twelve
directions in circular order from U₀. A quarter turn adds
three, and Uᵢ has index i or 4i, respectively. In the
boundary case of coincident directions use the acute
order with a slight perturbation, justified below.

At group i write each pair using X coordinate one as

    X + t Uᵢ,       X − Uᵢ/t,       t > 0.

Order the two pairs by increasing t. Call their leaves
positive and negative respectively.

For two groups use the orientation in which the turn from
the first direction to the second is between 0 and 180°.
For cross contacts only, reverse the second direction in the
obtuse case to make the dot product p nonnegative. Reversal
interchanges positive and negative leaves and reverses the
order of the two pairs at that group.

At p = 0 there are no cross contacts here. Otherwise a
cross contact between parameters t,s uses opposite leaf
signs. Put a plus in its cell of a two by two grid if
the first leaf is positive, a minus otherwise. Then

    t/s = 1/p for a plus,      t/s = p for a minus.

For two occupied cells ordered by increasing first index
and decreasing second index, with at least one change, the
sign must strictly increase from minus to plus. Listing
all partial grids satisfying just this rule gives **20**
choices including the empty grid, all with at most three
entries. Apply this separately to the three group pairs.

Return to the original directions. A cross contact supplies
a blocker on the positive side at the first leaf exactly
when the second leaf is positive. At the second leaf it
supplies the positive side exactly when the first leaf is
negative. This uses the positive sine of the turn. Identify
the symmetries of reversing all three line orientations,
reflecting the order, and in the obtuse case cyclically
permuting the groups.

## 3. Row directions

Within each group a row hits at most one leaf of each
pair, with different slots for different hits by uniqueness
of the common perpendicular. If there are two hits, project
towards the label Vᵢ. In the plane of X,Uᵢ the two pairs
supply two residues modulo 90° in increasing order of t.
A hit on the negative leaf has its projection in quadrant
zero for a positive side, a hit on the positive leaf in
quadrant three. Add two quadrants for the negative side.
This follows by taking the projection perpendicular to the
leaf. The two slots are nonorthogonal to Vᵢ. A zero
component would put the slot at the mate of the hit leaf.
Thus their projected angular separation exceeds 90°, so
their indices among the eight directions differ by three
or five modulo eight.

Now project towards X. A slot hitting a leaf in group i
has Uᵢ component of the **opposite** sign to that leaf.
Its Vᵢ component has the recorded side sign. This confines
its direction to three consecutive open cells of the twelve
directions in §2. Intersect the allowed cells at each slot,
and require a choice for all three slots with pairwise
cyclic distances at least three cells. This is necessary
because projections of two orthogonal active rays have
negative dot product.

The cell test uses only strict component signs and strict
separations. At a boundary configuration perturb the three
horizontal directions into the acute order and the three
row directions off boundaries, preserving all those strict
tests. No perturbed equality is needed. The cross grid and
the two-hit test above use the original vectors.

Generate one representative under permuting the slots of
a row. Forbid a row hitting two leaves joined by a cross
contact by the three-base rule. A single slot cannot hit
a leaf and a cross neighbour of its mate. Otherwise the
slot would equal that mate by uniqueness and belong to the
pair it hits. Require a witness for each cross contact and
hit even on the pairs with just this row.

## 4. Combining three rows

For each of the 64 assignments on the six pairs that
respects the cross contacts, count the choices remaining
in each row after the hits.

* Some row must have at most one choice. With two per row,
  each possible contact between rows forbids only one
  quarter of assignments and there are at most three.
* If just one row has a single choice and the others have
  at least two each, both others must have exactly two.
  Otherwise take the single choice. At least two choices
  remain in one row and one in the other, sufficient to
  avoid their one possible conflict.

The checker orders rows by decreasing number of new side
demands supplied beyond the cross contacts. Use sorted
triples, allowing repeats. At the first two rows keep the
upper bound on the further demands the next rows can meet,
requiring at least 22 in all. To find the third row use any
assignment requiring it to have at most one choice or to be
empty by the two rules. If there is no such test but the
missing side demands are in two or more different pair and
side classes, take one demand from each of two classes. The
third row must supply at least one of the two. These checks
only shorten the candidate list. Test the side, assignment
and witness conditions on every resulting triple.

There are 27 ways to pick a slot from each row. Mark a
triple of slots live if some assignment on the pairs is
consistent with it. For each cross contact and hit, also
mark the triples that could witness its necessity. Branch
on an uncovered live triple with fewest available contacts
between rows, keeping at most one contact per row pair.
Every fixed cross contact and hit must retain a possible
witness. At a cover require all slots to have contacts and
the bound on m in §1. Stopping at a cover is sufficient by
minimality of the sought contact set.

Apply the square test of 056by8, this time with at most one
identification. Neither two leaves nor two slots from bases
joined by a retained contact may be identified. At a square
try both possible opposite identifications subject to these
restrictions, then require no square. Apply
[squared-cosine intervals](../squared_intervals.hpp) including
the three labels and X. Cache only by equality of the whole
adjacency matrix after reordering.

## 5. Check

Run the [program](three_labels.cpp) with assertions enabled.

    g++ -std=c++17 -O3 -march=native three_labels.cpp -o /tmp/three-labels
    /tmp/three-labels


For each order and number of cross contacts, the numerical
lines count cross diagrams passing the initial tests, row
options at diagrams reaching the combination step, the
number of such diagrams, first two rows, row triples
passing the assignment and side tests, and those retained
after the initial witness tests. The last line for each
order counts covers and interval tests. Summing by order
gives the following totals.

| Order | Row pool | Diagrams combined | Row triples after witnesses | Covers | After squares | After cache | Beyond depth one | Left |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Acute | 11,377 | 1,299 | 43,200 | 4,744 | 2,485 | 1,325 | 4 | 0 |
| Obtuse | 11,395 | 588 | 829,546 | 83,950 | 34,143 | 10,170 | 109 | 0 |

The deeper tests used depths 8, 34 and 64 as needed.
None survived. The run took about 56 seconds on one core.
