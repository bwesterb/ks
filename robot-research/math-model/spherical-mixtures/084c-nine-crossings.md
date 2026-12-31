# Nine crossing pairs do not suffice on two small sides

**Theorem, computer-assisted.** Split a family of at most
32 distinct real rays in dimension three into two sides of at
most sixteen each. Suppose no basis crosses. If the family is
uncolourable, the cut has **at least ten perpendicular pairs**.

In fact it is possible to satisfy every internal basis and pair
and **any nine specified crossing pairs**. For this stronger
statement it suffices that the two internal graphs together with
the specified pairs contain no crossing triangle. Any other
crossing edges and any bases using them can be ignored.

The size restriction is on the pieces, with no bound on their
numbers of bases. [084b](084b-coupling-the-pieces.md) applies
an averaging argument when the pieces can follow the squared
projections. Here we use their entire sets of colourings.

## 1. The equality case of the nine-pair bound

Take a counterexample minimal under deletion of rays, keeping
the induced internal graphs and the specified crossings that
remain. Every ray belongs to a basis and has degree at least
three in this graph. Otherwise it can be restored at zero or,
at degree two in a basis, according to its two mates.

Fix just **one** proper three-colouring of each internal
graph, possible by [073](../three-colours/073-seventeen-to-need-four.md).
A label class is a KS selection since every triangle uses
each label once. Each of the nine ways to combine two label
classes needs a conflicting crossing. A crossing conflicts
with exactly one such combination. Thus there are nine pairs,
which we display as a three by three array. The cell in row i
and column j holds the pair whose left endpoint has label i
and right endpoint has label j.

Consider the array of left endpoints. Each column has three
different rays and **hits every KS selection on the left**.
Indeed a missed column allows the corresponding label class
on the right. Every left ray of internal degree two occurs
somewhere. No ray x can occur three times. If it did, it would
be the only crossing endpoint in its label class. On the right
adjoin x and prescribe it at one, possible through nineteen
rays by [051](../connectivity/051-cuts-and-types.md).
This avoids all its crossing neighbours, so the two selections
would combine. The same conditions hold on the right with
rows and columns exchanged.

## 2. A finite test

Run [nine_edges.cpp](nine_edges.cpp) here with assertions enabled.

    c++ -std=c++20 -O3 -march=native ../connectivity/low_degree_mates.cpp -o /tmp/cogen
    c++ -std=c++20 -O3 -march=native nine_edges.cpp -o /tmp/nine
    /tmp/cogen --list 16 | /tmp/nine

The input gives every square-free graph covered by triangles
through order sixteen by
[051g](../connectivity/051g-low-degree-mates.md).
Four-cycles are impossible even with chords, by uniqueness of
the common perpendicular. Make the following tests on **each**
side, with its own labels as rows. These operations are on
the actual graph from the generator.

* List all independent sets meeting every triangle by branching
  at an unmet triangle. A partition into three such sets is a
  proper three-colouring. Find one by trying the sets containing
  the first remaining vertex at each step. Graphs with none are
  excluded by 073.
* Find all triples hitting every selection. Such a triple has
  one ray of each label, so for each pair of labels 0 and 1
  intersect the selections avoiding both to get all possible
  third rays. List multisets of three triples as columns with
  the restrictions in §1. Their order can be fixed here since
  all relative permutations are tried below.
* Up to nine triangles reject graphs failing the contact and
  path sign equations of
  [056bp21 §2](../base-types/056bp21-thirty-contacts.md).
  The procedure skips this rejection at higher counts.

The following are the sizes before joining. The second column
counts input graphs, the last counts arrays after all local tests.

| Rays | Graphs | Arrays |
|---:|---:|---:|
| 3–10 | 47 | 29 |
| 11 | 69 | 83 |
| 12 | 263 | 376 |
| 13 | 1,279 | 3,080 |
| 14 | 7,176 | 23,077 |
| 15 | 54,227 | 231,309 |
| 16 | 488,458 | 2,731,212 |

## 3. Ninety tests done in parallel

For each array store ninety bits. Turn on a bit under the
following conditions.

* For each of 27 patterns of one cell per column, a selection
  uses **exactly** those three cells. This counts occurrences
  of rays, so a repeated selected endpoint uses two cells.
* For each of 27 patterns of one cell per row, a selection
  avoids all three endpoints.
* For each unordered pair of cells in a common row, the
  endpoints coincide. For cells in a common column, their
  endpoints have graph distance at most two. In the remaining
  pairs of cells, the endpoints are adjacent. These are
  9 + 9 + 18 bits.

This gives 321,095 distinct keys, 53,278 of them possible
on a side through order fifteen. The full check includes two
sides of size sixteen as well. For each of 36
independent row and column permutations transpose the right
array into left coordinates. This interchanges the first
two blocks and the row and column cases of the third block.

The two keys must be disjoint. A common bit in the first
two blocks gives compatible selections. In the last block,
two neighbours of the same crossing endpoint must have
internal distance at least three, by the crossing triangle
and square exclusions. Adjacencies on both sides make a
square. Pairs in the same row cannot be adjacent on their
row-labelled side, since their labels agree.

The code stores sets of left keys in bit vectors. For each
byte position and byte value prepare the set disjoint in
that byte. Intersect the twelve sets for the right key.
Return to the **full arrays** of every compatible key pair
and install the nine edges. Check for remaining squares,
then test directly whether any two selections combine.
For each still uncolourable graph use the squared-cosine
interval test of [073 §2](../three-colours/073-seventeen-to-need-four.md)
at depth two. It allows extra perpendicularities.

| Side sizes | Disjoint keys, counting arrays | Squares | Uncolourable after removing squares | Survive intervals |
|:---|---:|---:|---:|---:|
| 12,16 | 10 | 0 | 0 | 0 |
| 13,13 | 4 | 0 | 4 | 0 |
| 13,14 | 12 | 0 | 12 | 0 |
| 13,15 | 68 | 4 | 64 | 0 |
| 13,16 | 1,848 | 286 | 1,314 | 0 |
| 14,14 | 40 | 0 | 38 | 0 |
| 14,15 | 218 | 18 | 200 | 0 |
| 14,16 | 9,504 | 3,203 | 5,265 | 0 |
| 15,15 | 5,202 | 3,748 | 1,326 | 0 |
| 15,16 | 170,780 | 104,237 | 49,836 | 0 |
| 16,16 | 4,633,950 | 2,503,343 | 1,501,897 | 0 |

All other rows are empty. Counts include multiplicity under
the relative permutations. Thus the abstract obstruction
really occurs in many joins, but every one fails the necessary
geometric identities.
