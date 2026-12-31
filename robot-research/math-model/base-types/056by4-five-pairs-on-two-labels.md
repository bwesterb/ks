# Five pair contexts on two labels

In the union R of nine listed bases of real rays in
dimension three impose every perpendicular pair and all nine
bases. Additional unlisted geometric bases are allowed.

**Theorem, computer-assisted.** Any two distinct rays A,B
in R with total listed multiplicity at least five
can simultaneously receive zero. There is no bound on |R|.

For six occurrences the stronger listed-basis result is
[056by](056by-six-pairs-in-two-planes.md). For perpendicular
A,B use [056by2](056by2-separated-stars.md). This proof
handles arbitrary contacts between the stars through
the two labels. The finite check has just **123 orders**
of five real parameters after taking logarithms. Additional
real degrees of freedom in the other bases need only
inequalities.

Assume failure. By [056bi](056bi-two-zero-cost.md) we have
|R| ≥ 21. Selecting their common perpendicular X is
impossible. In particular X is external by 027c. All nine
bases must be distinct and the two marks cannot share a
basis. By 056by and [056bo](056bo-four-pairs.md) we have
three bases through A, two through B,
and four others. The first five give binary pairs when
setting A,B zero, one pair of leaves for each occurrence.
The four others give rows of three slots. Keep every slot
besides the occurrences of A,B, even if it is perpendicular
to X. All leaves are distinct. Within either group of
pairs through one centre they are distinct by the basis
condition, and a common leaf would be X.

## 1. Minimal contacts on formal slots

There are 22 slots and at least 19 distinct rays in them.
A simple incidence cycle therefore has at most three contexts,
since each joining ray must repeat. A three-cycle would
put three distinct bases on the same triangle. Use
[056al §1](056al-splitting-repeated-slots.md), just on the
eligible slots. Its proof only needs nonempty contexts and
the intersection property of the original bases. Thus we
can regard the slots as separate vertices. Select one per
context, forbidding selection of both ends of each contact,
meaning a perpendicular pair of **slots from disjoint
original bases**. This still has no solution. Retain an
inclusion-minimal set of contacts keeping it so. A retained
contact must have a witness, meaning a selection
violating just that contact. Every slot needs a retained contact. Indeed
one may satisfy the other eight bases setting A,B zero by
selecting X as in [027c](../zero-arcs/027c-nine-required.md).

Write m for the number of retained slot contacts. A blocker
of a leaf at A is the slot across such a contact. Orient
it towards X and call its side the sign of its component
on A, using the representative of A defined below. Neither
component vanishes. A perpendicular ray to both X and
the leaf must be A. A perpendicular ray to A and the leaf
must be the mate in the same pair, whose occurrences
cannot be in a disjoint basis. Use analogous signs at B.

Use [056ae](056ae-blockers-on-both-sides.md) as in 056al
with slot contacts and its original table for five pairs.
The possibility of extra zero-height slots is covered by
[056bj §2](056bj-nine-base-cost.md). A pair is good when each
leaf has blockers on both sides. Then

* At least three pairs are good.
* If m < 25, all but possibly one pair are good. The
  remaining pair has some one side present at both leaves.

Call contacts between pairs cross contacts, and those between
a pair and a row hits. No two pairs at one centre have a
contact. Within any one row a slot hits at most one leaf
at each centre, by uniqueness of the common perpendicular.
A row hits a given pair at most once since two disjoint
bases have at most one contact.

### Repetitions and short cycles

Use a graph on the formal slots and the two centres, including
all nine bases and the retained contacts. Additional triangles
are allowed.

A formal square needs an identification of one pair of
opposite vertices since the actual geometry has no square.
In particular, no two distinct slots of one row can hit
perpendicular leaves. The only possible identifications on
that square would equate a leaf with a slot in the other
contact at that row, violating disjointness. A slot may hit two
perpendicular leaves. A slot hitting
two leaves cannot have those two share a neighbour by
a within-pair edge and a cross contact. Indeed the
neighbour would equal the slot and the former edge would
place it in one of the pairs it hits.

## 2. Ordering the pair parameters

Choose unit directions U,V normal to X in the planes of
the A and B stars respectively, with 0 < p = U·V < 1.
Use A in the direction V−pU and B in the direction U−pV.
Represent each leaf by its vector of X coordinate one.
At A its two possible values in pair i are

    X + tᵢ U,        X − U/tᵢ,        tᵢ > 0.

Use V for B. Name these positive and negative leaves. At
each centre order the pairs by decreasing t. The positive
leaf of i hits the negative leaf of j in the other star
precisely when tⱼ = p tᵢ.

For any row slot making a hit, write W for its vector of
X coordinate one and put f = W·U and g = W·V. The two
signed components determining its sides are proportional to

    g − p f       at A,       f − p g       at B.

If the slot hits a leaf at A, then f equals the slope of
the mate leaf, either tᵢ or −1/tᵢ. Similarly a hit at B
fixes g. In particular a double hit has both its sides
determined.

One more test uses a row supplying two hits at A. Then
no slot of this row can be perpendicular to A. Indeed each
of the two hitting slots already has a leaf as its unique
neighbour in the plane of the star. A perpendicular mate
in the row would equal that leaf, contrary to disjointness.
Let the two hitting slots have slopes f₁,f₂ and sides s₁,s₂.
Suppose the third slot hits a leaf at B, fixing its g and
side s at B. Its own side at A is some d ∈ {−1,1}. Its
unknown slope z on U satisfies

    d (g − p z) > 0,      s (z − p g) > 0,
    d sᵢ (1 + fᵢ z) < 0      for i = 1,2.

The last inequalities use perpendicularity in coordinates
X,U,A. Try both d. Keep the row only if an open interval
for z remains in one of the trials. Use the same rule with
A and B exchanged.

### Why there are only 123 orders

The tests use only the two internal orders, and for
each pair i,j at different centres the comparison of
tᵢ with p tⱼ and tⱼ/p. Indeed the endpoints in the
open-interval test are p g, g/p and −1/fᵢ. The latter is a slope at
the star of the two known hits. A retained cross contact
fixes one of the comparisons to equality.

For a fixed actual obstruction keep just these forced
equalities and all **strict** relations needed in the tests.
An equality at a cross contact omitted from the minimal
set cannot be necessary. Write tᵢ = p^aᵢ, so that forced
equalities are aⱼ = aᵢ+1. The equality graph has degree at
most two. At any vertex the neighbour of greater exponent
is unique, and likewise for lesser, by the strict internal
orders. It therefore consists of paths, ordered by steps of
one along each path. Within a path every equality at
distance one is already a retained edge. Distinct paths
may now be shifted by independent small amounts to break
any remaining accidental equalities. This preserves the
strict tests. Thus each comparison with equality corresponds
exactly to a retained cross contact.

For enumeration multiply exponents by five and replace
each strict difference bound by a closed one, tightened
by one unit. Every realizable order still has a feasible
integer solution. Indeed view the difference bounds as
edge lengths, with tight equalities in both directions.
On a simple cycle of at most five edges containing a
strict bound the original integer length sum was at
least one, so scaling by five and tightening leaves it
nonnegative. Other cycles need no change. Shortest path
lengths from a new source joined to all five vertices by
zero edges thus solve the tightened system. Each lies
between −24 and 0, since only four edges of length at
least −6 can follow the source on a simple shortest path.

Translate to minimum zero. Enumerate the resulting integer
values between zero and twenty-four and keep one representative
of each comparison table. Simultaneously reversing U,V
negates the exponents and reverses the internal orders, so
identify these two tables. This gives 123 possibilities.
For exact sign tests one may use p = 1/32 and tᵢ = 2^(−aᵢ)
with aᵢ now the **scaled** integers. In the program slopes
are multiplied by 2²⁹. Thus division by 32 on even the
smallest positive slope is exact, and all comparisons
including multiplication by 32 fit in signed 64 bits.

## 3. Generating rows and choices

Orient a hitting slot first towards X. For the geometry
of its hits at A reorient it towards A, using its recorded
side. Its projection into the plane of the star points
along the mate of the hit leaf, with exactly the sign given
by that side relative to the mate directed towards X.
The projections of two slots hitting at that star have
angular gap strictly greater than 90° if the slots are
perpendicular. Their projected dot product is negative
after subtracting their positive A components. This applies
both within a row and to contacts between rows.

At a centre with n pairs, use direction codes 0 to 4n−1
in order. Each quadrant has n directions, ordered by
increasing t. Thus the required gap means cyclic distance
greater than n. At each row try the subsets at A and at
B with this separation, at most one direction per pair.
Place A hits in code order and try all placements of B
hits, ordering otherwise empty positions by their B code.
Apply the tests above. A row hitting all three pairs at
A is determined by its three codes as in 056by2 §2. Two
such rows cannot have the same triple of codes.

Select four rows. For the first alternative of §1 with
all but one pair good and a common side at that pair, try
each choice of the pair and side. Branch on a required
side at one leaf missing so far. Try all rows furnishing
it, excluding earlier alternatives from later branches.
Repetition of the current row is allowed. Once the demand
is met, take remaining rows in nondecreasing order. Count
each multiset under just its earliest qualifying demand.
For the other alternative m ≥ 25, take all four rows in
nondecreasing order of index, using rows sorted by decreasing
hit count. The total hit count must be at least 19 minus
the number of cross contacts, since there can be at most
six contacts between rows.

Use the 32 assignments of the five binary choices to
check necessity of each selected contact before any
between-row contacts are inserted. A contact between
a slot and each of two leaves must restrict the slot
strictly more than either hit alone. The tests on
partial rows are necessary since further restrictions
cannot supply a missing witness.

## 4. Contacts between rows

First try the 32 binary choices. If a valid assignment
leaves two or more slots at every row then it extends,
by the four-base lemma of [041d §1](../matching/041d-five-loose-bases.md).
As in [056bt2 §1](056bt2-five-base-volume.md) this applies
to choices on separate occurrences with contacts restricted
to disjoint original bases.

Use the 81 ways of choosing one slot per row. Mark as
live each tuple extending to a selection on the five
pairs. For each cross contact or hit also store those
tuples which would extend when that one restriction is
removed, violating it and no other. Each additional
between-row contact removes the tuples using both its
slots from all these lists. Every previously inserted
restriction must keep a witness.

Branch on a shortest list of possible contacts cutting a
live tuple, or a required contact at a slot with none.
Exclude earlier alternatives from later branches. Require
each new contact to cut a live tuple and keep those tuples
as its own witness list. At most one contact is allowed
between any two rows.

### Angular tests for contacts between rows

Use the projection around either centre from §3. Given
one hit in a row at that centre, every slot there has a
nonzero component on the centre and a nonzero projection
into its perpendicular plane. Indeed any slot normal to
the centre and the hitting slot would equal the leaf.

Double the direction codes, reserving odd indices for
the open intervals between known directions. For any
slot with no code keep every index of cyclic distance
greater than 2n from all codes in its row. With no codes
at all, leave every index available. A contact across two
rows each with a code requires some pair of available
indices at cyclic distance greater than 2n, allowing also
equality if both are intervals. This follows since quarter
turns add exactly 2n on these indices. The test costs
nothing when either row has no code, as the opposite
direction is available.

### Bounds at the slots

For a leaf or hitting slot v, let S(v) consist of all
bases at the far ends of its retained contacts. At a leaf
also include all other bases in its own star. These are
distinct bases and none contains the actual ray v. Write K
for the size of S, thus the retained contact degree plus
two on leaves at A, one on leaves at B. Each such v
has nonzero X coordinate. The quadrant argument of
[056by3 §1](056by3-horizontal-labels.md) gives K ≤ 6.
Indeed its own base and S(v) are all in L(v). That
argument meets the listed bases, so allowing additional
unlisted triples makes no difference.

If two such slots v,w are in contact then

    K(v)+K(w) ≤ 8 + number of common neighbours
                     in the formal graph.                      (1)

For the union bound use v,w and their common perpendicular
as frame axes, orienting them to place X in the closed
positive octant. If a listed basis contains both v and w
it is already outside the union. Otherwise select all
nonaxis rays in the octant, including X. They are
independent since each has at least two positive coordinates.
This meets every listed basis having a slot perpendicular
to v or w by the [frame lemma](../../notebook/23-sharper-rules.md).
Indeed a basis through an axis has an eligible slot among
the other two since the frame itself is unlisted. If a
nonaxis slot in a coordinate plane misses the projective
octant, its mates project into the octant in that plane,
and at least one has the right sign on the remaining
coordinate. Thus some listed basis is outside S(v) ∪ S(w).

Each base in the intersection has a slot normal to v
and one normal to w by definition. They must be the same
slot since otherwise they form a square with v,w. Neither
of v,w belongs to this base. This common slot cannot be
a centre, since v,w cannot be two leaves in the same star
and no retained contact uses a centre. Thus distinct
intersections supply distinct formal common neighbours.
This proves (1).

Both tests are valid on partial graphs. Adding one contact
increases the common-neighbour count in any fixed inequality
by at most the simultaneous increase of its left side.

### Final test

When no live tuple remains, check for a square. If found,
try either identification of opposite slots. Distinct
leaves cannot be identified, and two occurrences of one
ray cannot have any contact between their bases. Repeat
until there is no square or three identifications are used.
Discard any remaining square at that point. Test each
resulting graph, including X as formal
common perpendicular to A,B, by
[squared-cosine intervals](../squared_intervals.hpp).
The test allows coincident rays at nonadjacent vertices
so no additional identifications need be guessed.

## 5. Reproduction

In this directory run with GCC supporting C++17 and
128-bit integers, keeping assertions enabled.

    g++ -std=c++17 -O3 -march=native five_pair_slots.cpp -o /tmp/five-pair-slots
    /tmp/five-pair-slots

The [driver](five_pair_slots.cpp) uses the [order and
row generator](two_star_order.hpp) and [contact search](five_pair_slots.hpp).
A line starts with a six-digit key, comparing each pair at
A in turn against the two at B, all in decreasing t order.
For row i and column j, digits 0,1,2,3,4 record the five
regions of aᵢ−aⱼ relative to −1 and 1, with 1,3 giving
equality at the respective boundaries before scaling.
The number c of retained cross contacts therefore equals
the number of odd digits.

After the key the outputs are numbers of generated rows,
four-row trials meeting the side bounds, trials passing
the initial four-base check, nodes of the search between
rows, covers reaching the final check, and interval tests
at depths 1,2,4, followed by any survivors. The next depth
is tried only on unresolved cases.

| c | Keys | Trials | After four bases | Nodes | Covers | Depth 1 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 28 | 12,472 | 12,472 | 37,660 | 2,367 | 2,241 |
| 1 | 50 | 80,891 | 80,879 | 297,586 | 26,183 | 22,663 |
| 2 | 36 | 370,944 | 370,693 | 2,147,312 | 176,435 | 137,750 |
| 3 | 8 | 335,469 | 334,744 | 3,438,952 | 234,399 | 185,185 |
| 4 | 1 | 108,954 | 108,452 | 1,733,746 | 84,706 | 68,568 |

Across 416,407 initial interval tests, 26 reach depth
two, and five reach depth four. All are excluded.
