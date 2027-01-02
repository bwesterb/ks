# At most two exceptional bases from fifteen onwards

Let X be a ray-critical uncolourable family of at most thirty
distinct real rays in dimension three. Impose every perpendicular
pair and all T geometric bases. Call a basis **exceptional** if
all its rays occur only there and have degree three.

**Theorem, partly computer-assisted.** There are **at most
three** exceptional bases. When **T ≥ 15 there are at most
two**.

These are precisely the bases whose omission can prevent a
single-miss selection from generating X by
[107zzk](107zzk-generation-at-any-base-count.md). Every
exceptional basis F can indeed be omitted alone. Delete its
three private axes and colour the rest by criticality.

**Prescribing a ray.** Any ray x with at most thirteen bases
off it occurs in an independent selection missing just one
basis and generating X. Through T = 14 use
[107zzi](107zzi-generation-through-a-prescribed-ray.md).
Otherwise double at most two exceptional bases off x and
apply [107zze §1](107zze-many-misses.md). The bound of fifteen
units allows no exceptional miss, and 107zzk gives generation.

## 1. Deleting groups of three axes

Every exceptional basis has three distinct contacts, the unique
external neighbours of its axes. By
[107zze §2](107zze-many-misses.md#2-exceptional-misses-and-their-contacts)
all these groups are disjoint and no contact belongs to another
exceptional basis.

Remove any e exceptional bases, including their 3e axes.
The remaining Y has k = T−e bases covering n ≤ 30−3e rays.
A **row** means an independent selection meeting every basis
of Y. Every row must contain a whole group of three contacts.
Otherwise each removed basis has an axis with unselected
contact, and these axes together complete the colouring.
Each group occurs in some row, by criticality applied to
deletion of its basis alone.

At T = 12 use [064fa §1](../island-skeleton/064fa-generating-caps.md)
for the bound of three. At T = 13,14 try deleting four.
At T ≥ 15 try deleting three. The latter requires
3(T−3) ≤ M(21) = 45 by
[104g](../projective-incidences/104g-perpendicular-pairs-through-twenty-three.md),
so it remains to test T through eighteen.

## 2. Two tests for three groups

At e = 3 a row is required to contain at least one of three
triples, say A,B,C. There are two further useful properties.

1. The union of the rows contains all but at most one vertex.
   Indeed Y has at most 21 rays. Use
   [051s](../connectivity/051s-at-most-one-zero.md), or at
   n < 20 require every vertex by
   [056bl](../base-types/056bl-forced-zero.md).
2. **The rows not containing A have empty intersection**, and
   likewise for B,C. Restore the exceptional basis with
   contacts A, leaving at most 24 rays. Every given vertex
   of Y can be set to zero there by
   [093](../forced-one/093-two-wings-at-twenty-four.md).
   Restriction gives a row not containing A.

Both tests still hold on retaining only some of the pairs
outside the bases of Y. Each row for the full graph remains
a row for the partial graph. In particular any apparent
obstruction using two triples alone fails the second test.
Indeed every row avoiding the first then contains the second.

## 3. Generating bare diagrams

Here are details for the [checker](exceptional_bases.cpp).
A bare diagram retains only pairs inside bases of Y. Use
the generation on the graph of bases in 107zzi §3. Every
multiplicity is at most max(3,T−11) by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md),
[092h](../eight-off/092h-no-fourfold-at-fourteen.md) and
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md).
The sum of multiplicities in a basis is at most max(7,T−7)
by [057zj](../large-stars/057zj-eight-off-frame.md),
[092e](../eight-off/092e-nine-at-fourteen.md) and
[092](../eight-off/092-nine-off-a-frame-at-fifteen.md).
These multiplicities are unchanged on deleting the axes.
At n rays impose 3k ≤ M(n) by
[104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md)
and 104g. Use the determinant signs of
[057zzaf](../large-stars/real_path_signs.hpp).

For four groups generate the bare diagrams directly. For
three groups generate the first twelve bases allowing the
multiplicity bounds at T = 18. Their union has 18–21 rays
by 104f. Add a thirteenth, fourteenth and fifteenth basis
in succession whenever possible. Its vertices may be new
or existing, pairwise at distance at least four before
addition. Keep the signs test, deduplicate by the graph
and allow at most 21 vertices. Every final diagram has
such an ordering. Impose the actual multiplicity bounds
when testing each stage.

All additional perpendicular pairs in Y must have
multiplicity sum at most T−9 by
[092f](../eight-off/092f-extra-pairs-through-thirty.md)
and must join vertices at distance at least four. Thus
they create no triangle or square. At most M(n)−3k such
pairs are available.

## 4. Four groups

Form all rows of the bare diagram. A surviving row must
contain a further pair or a whole contact group. Branch on
one row as in 107zzi §3, allowing **any** disjoint triples
as groups, and at most four. The edges of each triple are
forbidden. Continue until every row has been obstructed.
At each terminal test the squared-cosine intervals of
[the common checker](../squared_intervals.hpp) at depth
eight on the graph in Y, then with the exceptional axes
and their edges for the assigned groups. Leaving out
unassigned groups only weakens the test.

| T | Bare | After signs | Rows | Nodes | Terminals | Pass intervals |
|---:|---:|---:|---:|---:|---:|---:|
| 13 | 331 | 326 | 20,539 | 1,617,860 | 156 | 0 |
| 14 | 214 | 175 | 5,532 | 133,247 | 0 | 0 |
| 15 | 35 | 3 | 37 | 27,548 | 2,778 | 0 |

The final row is included as a separate check at the boundary.

## 5. Three groups

Enumerate the additional pairs first in increasing order and keep a bit mask of rows
left. The bare diagrams at these parameters give at most
64 rows, checked directly. Test signs after each added pair.
An edge hitting no remaining row may be skipped. Removing
it leaves the row set unchanged even after imposing further
edges, and all geometry tests allow omitted constraints.

On each resulting graph impose §2. For every candidate triple
of vertices store its mask of rows selecting all three.
Require three disjoint triples whose masks together cover
the rows. At each step take an uncovered row and try the
triples covering it. The pivot order only removes repetitions.
When a triple fails the second test of §2 on the bare diagram
it is already impossible on the final graph.

Before testing the triples geometrically, use depth-eight
intervals on the graph of Y. On passing, restore the three
exceptional bases with their assigned contacts and test again.

### Isolated bases

On three bare diagrams, all with k = 12 and n = 21, there
is a basis D disjoint from all others. Each axis of D must
have an extra neighbour in Y.

Indeed if an axis had none then it would have exactly one
outside Y by minimum degree and disjointness of contacts.
Call that neighbour b in a deleted basis F. Remove D and F,
leaving at most 24 rays. Use 093 to give the contact of a
different axis of F zero. Restore that axis and the original
axis of D at one, completing a colouring.

On these three diagrams keep even the pairs hitting no row.
Assign the three axes of D in order of their first extra
neighbours. In one diagram the other eleven bases are
[108b (1)](../basis-graph/108b-the-first-forced-field.md).
By the exact calculation there they admit no further
perpendicularities among their eighteen rays. The checker
detects this diagram by its graph key.

### Results

The graph counts after signs below also impose the actual
multiplicity bounds. The row counts are on those bare diagrams.

| T | Bare | After signs | Rows | Nodes | Signs pass | First interval calls | Graphs left | Restorations | Pass |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 15 | 9,615 | 6,822 | 290,335 | 21,834,873 | 6,814,778 | 181 | 138 | 1,604 | 0 |
| 16 | 3,931 | 367 | 6,317 | 36,662 | 10,140 | 622 | 550 | 13,682 | 0 |
| 17 | 228 | 4 | 43 | 8 | 5 | 2 | 2 | 4 | 0 |
| 18 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Correction. The first run used a 32-bit iterator on a 64-bit
mask when indexing the triples by row. Replaying with all
64 bits changes the row for T = 15, with 81 further
restorations. All fail as before.

## 6. Replay

Use Python 3 and a C++20 compiler, keeping assertions enabled.
Run [the driver](exceptional_bases.py) from this directory.
Use `--groups 4` or `--groups 3` for one part.

    nice -n18 python3 -B exceptional_bases.py
