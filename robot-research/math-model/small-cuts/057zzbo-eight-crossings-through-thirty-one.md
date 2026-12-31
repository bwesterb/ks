# Eight crossing pairs through order 31

**Theorem, partly computer-assisted.** Split a real KS family
of at most 31 distinct rays in dimension three into two disjoint
parts of at most sixteen each. There are **at least eight**
perpendicular pairs across the cut, counting all pairs in
bases too. The total number of bases is unrestricted.

The seven-pair bound of
[084d](../spherical-mixtures/084d-seven-across-every-balanced-cut.md)
left two cases. [057zzbn](057zzbn-eight-crossing-pairs.md)
excluded most orientations. This note finishes both cases by
restoring the rays of the larger part left uncovered by its
internal bases. There can be as many as six such rays, all
covered by crossing bases in the original family.

## 1. Orientation

Pass to a ray-critical KS subfamily. All its rays lie in bases
and have degree at least three. With at most seven crossing
pairs we have exactly seven, and by 057zzbn we may write
the parts as A of size sixteen and B of size at most fifteen.
There are k crossing bases with k = 2 or 3. Each has a
distinct singleton member in B called its centre and two
mates in A. The other e = 7−2k crossing pairs are extras.
Write them as x_i in B perpendicular to y_i in A.

We use [057zzbj](057zzbj-five-shared-rays.md). If all pairs
and bases are imposed on at least one of two sides of size
at most eighteen each, there must be at least five common
rays. Here the following applications suffice.

* With k = 3, y cannot be a mate in any crossing basis. If it
  were, copy both mates of that basis to B and the other two
  centres to A. This covers all constraints with four copies.
* With k = 2, copy the centres to A. No extra can touch a
  centre and the y_i must be distinct. Otherwise at most two
  more copies, of y_i onto B, suffice. The x_i may repeat.
  No crossing basis can have **both** its mates among the y_i.
  Otherwise copy those two mates and the remaining y_i onto B
  and copy the other centre onto A. Also, dropping any one
  extra restores colourability. Copy the two centres onto A
  and the other two y_i onto B to cover the remaining constraints.

In both rows copy the centres onto A. On this enlarged side A′
impose the internal A constraints and the k crossing bases,
with their edges. No other constraints on the copies need be
imposed, since all internal B constraints and the e extra
pairs are tested separately.

## 2. Words on B

A word records the k centre bits, then e bits for the extra
endpoints of its side, including repetitions on B. Words are
compatible if they agree on the centres and use no common
extra. For a B word set T, write D for all A′ words
incompatible with every member of T. Thus every A′ word must
belong to D.

For certain necessary tests use D′, imposing in addition all
perpendicularities and bases among the centres and, if x
is a centre when k = 3, the edge from x to y. Every colouring
of the full geometric set A′ supplies a word of D′. Hence
on D′ each bit can be one and every two can be set to zero.
Use the nineteen-ray bounds 051e and 051c as in 057zzbj.
For k = 2 require also an odd number of words with binary
sum 11111 by [057zzbg](../even-bases/057zzbg-odd-cover.md).
Here A′ has eighteen rays. Moreover each of the three extras
must be the unique common extra of some words of T and D′
agreeing on both centres, by dropping that constraint.
This test uses the fact that x_i is outside the centres for
any of the three extras.

Delete each noncentre in B in turn. Some resulting word,
with a deleted endpoint set to zero, must be compatible with
some word of D′. Indeed ray criticality supplies this pair,
since deleting that ray affects no constraint imposed on A′
or among the centres.

Only centres may be uncovered within B. Each has at least one
neighbour in B. This follows by the degree bound unless
k = 3 and the extra touches that centre. If the centre were
isolated in B in this last case, include the extra on A′
and assign both other centres zero on both sides by 051c.
The isolated centre can then be made to agree. Also B has
at least one internal basis. Otherwise B would consist solely
of centres and A′ alone would contain the full family.

Use the [smaller-side checker](oriented_small.cpp). As in
057zzbn remove uncovered centres to start with a covered
graph. To restore them choose their sets of old neighbours
in nondecreasing mask order, allowing empty sets. Each
has pairwise distances at least three and any two sets
intersect in at most one vertex. Try all mutual edges on
the restored centres. Reject isolated vertices, triangles
through these centres and squares. Within B every vertex
of degree below three must be a centre or an extra endpoint.
Select all marks respecting this condition. Test the words
above and path signs as in 057zzbj. With u uncovered
centres in B the nonempty counts are

| k | u | Distinct extra endpoints outside centres | Records |
|---:|---:|---:|---:|
| 2 | 0 | 1 | 14 |
| 2 | 0 | 2 | 1,181 |
| 2 | 0 | 3 | 1,680 |
| 3 | 0 | 0 | 18 |
| 3 | 0 | 1 | 1,169 |
| 3 | 1 | 1 | 49 |

Apply all permutations of the centre positions and of the
extra positions separately. This gives 269 distinct profiles
D for k = 2 and 128 for k = 3. Respectively 37 and 30 are
maximal by inclusion.

## 3. Restoring uncovered vertices of A

Use the [larger-side checker](oriented_large.cpp). Remove the
u vertices of A uncovered internally. Call their set U and
the remaining vertices the core. Necessarily u ≤ 2k. On U
generate all graphs free of triangles and squares up to
relabelling. The vertices of U must be partitionable into at
most k parts each a singleton or an edge. Assign each vertex
to a crossing basis containing it to see this.

For each covered core of size m = 16−u, choose the core
neighbours N_i of each i in U. They have pairwise distance
at least three within the core, so at most floor(m/3) members
by disjoint closed neighbourhoods. For i,j in U use the
following tests against triangles and squares.

* Adjacent vertices have disjoint N_i,N_j with no edge
  between them.
* Vertices at distance two in U have disjoint N_i,N_j.
* All other pairs have at most one old neighbour in common.

For symmetry breaking order U by increasing internal degree,
breaking ties by index. For every automorphism of its graph
the first moved vertex has a neighbour mask at most that of
its image. This is safe by taking a lexicographic minimum of
the tuple of neighbour masks.

Within A, a core ray of degree two must be a y_i, as both
of its edges lie in an internal basis. A member of U has
at least one neighbour in A, its mate. If of degree one
in A it too must be a y_i, since at most one crossing
basis can use a given edge. For k = 3 this last exception
is impossible. These tests can be applied while attaching
the vertices. With j attached, at most (u−j) floor(m/3)
more core vertices of degree two can gain a neighbour.
Track how many extra endpoints remain available.

Choose k edges of A outside the internal bases, covering U,
as the mate pairs. Choose the e distinct y_i including the
required ones and respecting §1. To generate selections on A
extend all core selections by all independent choices from
U avoiding the selected neighbours. On an edge chosen as
a mate pair the centre is selected exactly when neither
endpoint is selected. Thus the words of A′ follow directly.

## 4. Checking the profiles

A word set on A′ can be retained only if it is contained
in some maximal profile D. The following shortcuts implement
this test.

* For k = 2 and each of the four centre patterns, intersect
  all A selections giving that pattern. For a given D count
  how many extra bits D forces to one there. This cannot
  exceed the size of the intersection, since the y_i are
  distinct. Encode both numbers up to three, using four for
  absence of that pattern. Check this against all maximal D
  before choosing the y_i. After choosing them form the
  32-bit type and check containment using two 16-bit tables.
* For k = 3 all D are closed under turning the last bit on.
  Hence we may include the word with last bit one for every
  attained centre pattern. Include the word with last bit
  zero exactly if y is absent from some selection with that
  pattern. Again keep intersections of selections for each
  pattern. If the intersection contains no eligible y, the
  last bit zero is required in D even before choosing y.

Use path signs on A and A′ and retain the following records.
The graph column counts neighbourhood assignments before
choosing the mate pairs. The record column includes choices
of mate pairs and extra endpoints passing the profile and
sign tests.

| k | u | Graphs on U | Graphs on A | Records |
|---:|---:|---:|---:|---:|
| 2 | 0 | 1 | 316,246 | 28,558 |
| 2 | 1 | 1 | 2,646,325 | 155,127 |
| 2 | 2 | 2 | 12,428,129 | 200,500 |
| 2 | 3 | 2 | 21,947,368 | 77,571 |
| 2 | 4 | 2 | 15,518,000 | 18,292 |
| 3 | 0 | 1 | 102,882 | 400 |
| 3 | 1 | 1 | 803,782 | 4,520 |
| 3 | 2 | 2 | 3,509,606 | 7,627 |
| 3 | 3 | 3 | 11,890,532 | 2,422 |
| 3 | 4 | 5 | 29,278,774 | 40 |
| 3 | 5 | 6 | 40,420,949 | 0 |
| 3 | 6 | 6 | 24,086,262 | 0 |

Finally join with every B row whose D contains the type,
including profiles that were not maximal. Identify the
centres and add the extra edges. Reject a triangle through
any supposed extra or a triangle through two centres and a
member of A. Both contradict the crossing list. Check for
squares and finally path signs.

| k | Joins | Pass triangles | Pass squares | Pass signs |
|---:|---:|---:|---:|---:|
| 2 | 6,147,852 | 16,736 | 5,858 | 0 |
| 3 | 212,795 | 775 | 24 | 0 |

No candidate remains. Run here with assertions enabled.

```sh
set -eo pipefail
c++ -std=c++20 -O3 -march=native ../connectivity/low_degree_mates.cpp -o /tmp/cogen
c++ -std=c++20 -O3 -march=native oriented_small.cpp -o /tmp/small
c++ -std=c++20 -O3 -march=native oriented_large.cpp -o /tmp/large
/tmp/cogen --list 15 | /tmp/small >/tmp/bs
/tmp/cogen --list 16 >/tmp/covered16
for k in 2 3
do
    /tmp/large "$k" /tmp/bs </tmp/covered16
done
```
