# Four crossing bases need another perpendicular pair

**Theorem, partly computer-assisted.** Split a real KS family
of at most 31 distinct rays in dimension three into two disjoint
parts of at most sixteen each. If at least four geometric bases
cross the cut, there are at least **nine crossing perpendicular
pairs**. In particular with exactly four such bases at least one
further pair crosses. The number of internal bases is unrestricted.

Here a crossing pair is an edge of the full perpendicularity
graph, as in
[084d](../spherical-mixtures/084d-seven-across-every-balanced-cut.md).
The [four-ray separator theorem](057zzbj-five-shared-rays.md)
instead concerns two overlapping sides. We will apply it to
some cuts after making copies.

## 1. The three sizes to check

Every crossing basis contributes two distinct crossing edges
and different bases cannot contribute the same edge. Suppose
there are just eight edges and four crossing bases. Pass to
a ray-critical subfamily. All eight edges survive by
[057zzbo](057zzbo-eight-crossings-through-thirty-one.md),
so the bases survive too. Every ray now belongs to a basis
and has degree at least three.

Call the singleton member of a crossing basis its centre.
By [057zzbp §4](057zzbp-affine-colourings.md) the four
centres are distinct. Copy each centre onto the opposite
side. All constraints now occur on at least one side, so by
057zzbj one side has grown past eighteen. Name it A′, the
other B′, and the original parts A,B. Write N for the size
of A and K for its number of incoming copies.

| K | N | Size of A′ | Maximum size of B′ |
|---:|---:|---:|---:|
| 4 | 15 | 19 | 16 |
| 4 | 16 | 20 | 15 |
| 3 | 16 | 19 | 16 |

In the last row let s be the one centre originally in A.

On either enlarged side distinguish two lists of constraints.

* The **full list** uses every geometric pair and basis there.
* The **reduced list** uses all internal constraints of the
  original part and the crossing bases completed by the
  incoming copies, including their edges. In this list each
  copy has degree two.

In both versions agreement on the four centres suffices for
a colouring of the whole family. A colouring of the original
part extends uniquely to its reduced list, because on an
incoming copy with mates i,j its bit is 1−x_i−x_j.

## 2. Words on the centres

Write P(T) for the following prescription property of a set T
of four-bit words. Each position can be one and any pair
can be zero. The words of the **full** lists on both sides
have P. Through nineteen rays use
[051e](../connectivity/051e-integer-forced-zero.md) and
[051c](../connectivity/051c-sharp-two-zeros.md).

The side of size twenty, if present, contains all four copied
centres with their bases. Every centre can be one by 051e.
If two of them cannot both be zero, the unique example of
[051f](../connectivity/051f-two-zero-equality.md)
applies. The two specified rays there have degree two, and
all other rays have degree at least three. In A′ the other
two centres therefore have to be adjacent. Their only possible
neighbours besides each other are their respective two mates.
Their edge cannot lie in a basis. Neither specified centre
has a free neighbour, and a third member in A would give
a crossing basis with centre in A. So this is an extra edge
between two vertices of degree three. Every extra edge of the example in 051c has an end of degree
at least four, a contradiction.

No three centres form a basis. Otherwise prescribe zero at
the fourth centre. On each side at least two of the three
basis choices remain possible by P. A common choice would
give agreement.

Let T be the word set of either **reduced** list. Besides P
we require the following two properties.

1. Some odd number of words in T sum to 1111 over the binary
   field. Apply [057zzbg](../even-bases/057zzbg-odd-cover.md)
   to the original part. The extension formula on each copy
   preserves odd sums in every coordinate.
2. On any three positions at least four patterns occur. Indeed
   all vectors of squared projections on the original part
   lie in the real affine span of the colourings by 057zzbp.
   Each part has at most sixteen rays. The extension formula
   is affine and gives the actual squared projection on every
   copy. At most three patterns on three centres would give
   an affine equation on their squared projections valid in
   all directions. In terms of the rank-one orthogonal
   projectors this says
   \[
       aP_i+bP_j+cP_k=dI,\qquad (a,b,c)\ne(0,0,0).
   \]
   For d = 0 this is impossible, since one rank-one positive
   term cannot balance a positive sum on two distinct lines
   or a single term on another line. For d nonzero the three
   vectors must span. Multiplying by the inverse of their
   column matrix and its transpose shows the inverse Gram
   matrix is diagonal. This would give a basis.

Call the three tests together R(T). Both P and R persist
under enlarging a word set.

## 3. Generating B′

Use the [smaller-side checker](four_crossing_small.cpp).
Write T_B for its reduced words, D for their complement
among all sixteen words and L for the words allowed by the
edges among the centres on the reduced list. Require

* R(T_B) and R(D), since all reduced words from A′ lie in D,
* P(D ∩ L), since the full words from A′ also lie in L,
* on deleting any noncentre in B′, at least one word in D ∩ L.

The last test follows by ray criticality. Such a deletion
leaves A′ and the edges among the centres unchanged.

Every noncentre in B′ is covered and has degree at least
three within the reduced list. An original centre there has
degree at least one, losing only the two contacts with its
mates on A. The copy, if present, has degree two in a basis.
Some basis is present on B′, since otherwise B′ consists of
centres alone, and A′ alone contains the whole family of
at most twenty rays, impossible by 051e.

Remove the u centres uncovered in the reduced list. Generate
the remaining covered graph as in
[054d](054d-balanced-three-ray-cuts.md), using the generator
of [051g](../connectivity/051g-low-degree-mates.md).
Restore those centres by the procedure of 057zzbo §2. Choose
their sets of old neighbours in nondecreasing mask order.
Each set has pairwise distances at least three in the old
graph, hence at most one third of its order by disjoint
closed neighbourhoods. Two sets meet in at most one point.
Try all edges among the new vertices, rejecting isolated
vertices, new triangles and squares. All vertices of final
degree below three must be among the four centre marks.

There is a shortcut for u = 4. In this case B′ allows 0000
and all singletons by selecting each centre and clearing the
other three. Hence A′ with its full list must allow every
word of weight two by P. The centres are pairwise nonorthogonal
and no weight-two word is possible on B′. Thus the union of
any two restored neighbour sets must meet every old colouring.

For each choice of marks use the word tests above, including
the deletion recursion of 057zzbj. Check also path signs as
in 054d. Here and below only the listed edges enter this sign
test, which is valid even with other geometric contacts.

| Size of B′ | u = 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|
| 5 | 1 | 0 | 0 | 0 | 0 |
| 11 | 9 | 1 | 0 | 0 | 0 |
| 12 | 14 | 4 | 0 | 0 | 0 |
| 13 | 166 | 38 | 0 | 0 | 2 |
| 14 | 643 | 356 | 5 | 0 | 0 |
| 15 | 5,658 | 2,291 | 90 | 0 | 0 |
| 16 | 52,962 | 22,798 | 681 | 2 | 0 |

All other rows are empty. These records are before checking
the particular sizes in §1 and before ordering the four marks.

## 4. Generating A

Use the [larger-side checker](four_crossing_large.cpp).
Remove the set U of u rays uncovered within A. Every ray of
U is a mate in one of the K crossing bases with centres in B,
except possibly s. Thus u ≤ 4+K. Assign each member of U to
one crossing basis containing it. This partitions U into at
most four singletons or adjacent pairs.

Each ray of U has degree at least two within A. Indeed one
other than s must have a mate in A. With only one neighbour
it could have only one crossing basis since two cannot use
the same edge, contradicting global minimum degree three.
When K = 3 and s is a mate in j of the other crossing bases,
we have the stronger inequality

    degree in A of s ≥ 2+j.

Move s across the cut. The parts still have size at most
sixteen. The move removes 2+j crossing edges and adds one
for each neighbour of s in A. Apply 057zzbo. Finally a
covered vertex of degree two in A must be s, since both
edges belong to an internal basis and cannot be used as
a mate pair.

Generate the possible graphs on U by adding vertices,
rejecting triangles, squares and failures of the partition
test above. These conditions persist on passing to induced
subgraphs. Up to isomorphism the counts from u = 0 to 8 are

    1, 1, 2, 3, 6, 10, 17, 24, 29.

For the isomorphism key use the smallest adjacency code
after sorting by degree and permuting equal degrees. For
each remaining covered graph on N−u vertices, restore U
exactly as in 057zzbo §3. Choose the sets of old neighbours
with the distance and intersection tests there. Break
symmetries using the first moved vertex of each automorphism.
Track the old rays of degree two which still need another
neighbour, allowing one exception when K = 3.

Choose K different edges of A outside the internal bases as
mate pairs. They must cover U except possibly s. When K = 3
choose s subject to the restrictions above. To obtain T_A,
the reduced words of A′, extend each old colouring by every
independent subset of U avoiding the selected old neighbours.
Read the K copy bits by the extension formula. In the mixed
case read s directly as the fourth bit.

## 5. Joining

Permute the four B′ marks in all ways, requiring the last
to be a degree-two vertex in a basis when K = 3. Respect
the size bounds in §1. Group the results by (D,L).
The precomputed table at T stores every group satisfying

    T ⊆ D,        R(T),        P(T ∩ L).

The last condition is necessary at T = T_A since T ∩ L
contains the full words of A′. If a partly accumulated T_A
is contained in no set with a nonempty table entry, stop
reading words. Check path signs on A and A′ before joining.

The graph column counts neighbourhood assignments on A before
choosing the mate pairs. A record includes the chosen mate pairs
and s if present, after the word and sign tests. Counts are
summed over the values of u.

| K | N | Ordered B′ records | Groups | Graphs on A | Records on A′ |
|---:|---:|---:|---:|---:|---:|
| 4 | 15 | 2,057,304 | 12,884 | 18,122,492 | 23,584 |
| 4 | 16 | 222,672 | 5,696 | 207,013,624 | 115,111 |
| 3 | 16 | 336,066 | 5,847 | 602,971,543 | 1,846,422 |

For every group at T_A join every B′ record by identifying the
four centres. Check that no two rays have two common neighbours,
first on pairs of centres, then on all pairs. Test path signs
and finally the squared-cosine interval test at depth eight
as in 057zzbo and 054d.

| K | N | Joins | Pass centre pairs | Pass all pairs | Pass signs | Pass intervals |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 15 | 20,399,159 | 27,169 | 5,826 | 0 | 0 |
| 4 | 16 | 24,134,811 | 17,850 | 12,740 | 555 | 0 |
| 3 | 16 | 677,925,003 | 110,680 | 62,338 | 3,903 | 0 |

No candidate remains. Run here with assertions enabled.
Each of the three calls to the larger-side checker should
have empty standard output. The tables go to standard error.

```sh
set -eo pipefail
c++ -std=c++20 -O3 -march=native ../connectivity/low_degree_mates.cpp -o /tmp/cogen
c++ -std=c++20 -O3 -march=native four_crossing_small.cpp -o /tmp/four-small
c++ -std=c++20 -O3 -march=native four_crossing_large.cpp -o /tmp/four-large
/tmp/cogen --list 16 >/tmp/covered16
/tmp/four-small </tmp/covered16 >/tmp/four-small-records
/tmp/four-large 4 15 /tmp/four-small-records </tmp/covered16
/tmp/four-large 4 16 /tmp/four-small-records </tmp/covered16
/tmp/four-large 3 16 /tmp/four-small-records </tmp/covered16
```
