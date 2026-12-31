# At least five rays in every balanced separator through order 31

**Theorem, computer-assisted.** Let A and B be sets of at most
eighteen distinct real rays each in dimension three, with at
most 31 rays in their union. Impose all geometric perpendicular
pairs and bases **within each side**. If at most four rays are
common to both sides, the two systems admit KS colourings
agreeing on every common ray.

Thus in a KS family through order 31, if two sides of size at
most eighteen cover the rays and there is no perpendicularity
between their exclusive parts, they have **at least five rays in
common**. In particular at order 31 both sides would have size
eighteen and exactly five rays would be common. This extends
[054d](054d-balanced-three-ray-cuts.md). It concerns a ray
separator. The seven-edge lower bound of
[084d](../spherical-mixtures/084d-seven-across-every-balanced-cut.md)
concerns crossing perpendicular pairs between disjoint parts
of size at most sixteen each.

**Expansion consequence.** At order n from 29 to 31, take
any group X of n−18 through fourteen rays in a KS family.
It must have at least five distinct neighbours outside X.
Otherwise take one side to be X with all its neighbours and
the other side all rays outside X, keeping the neighbours
there too. Equivalently, two disjoint groups
of at least n−18 rays each with no perpendicularity between
them leave at least five rays outside both groups.

The stronger formulation allows additional perpendicularities
between the exclusive parts if their constraints, and all bases
using them, are omitted. This is useful when removing a single
copy of a common ray.

## 1. Minimality and prescriptions

Suppose there is a counterexample and minimise |A|+|B|.
Call the common rays marks. The type of a side is the set of
bit strings it permits on the marks. The two types are disjoint.
After deleting any ray from either side the new types intersect.

Every ray belongs to a basis of at least one side and has degree
at least three in the union of the two side graphs. Otherwise
delete the ray from both sides, then restore it at zero if on
no basis, or according to its two mates if of degree two on
a basis. In particular all unmarked rays are covered by bases
on their own side. Each mark has an unmarked neighbour on
each side. If one side lacked such a neighbour, deleting just
that copy would keep every constraint on the other side or
among the remaining vertices.

There must be four marks. For up to three, the proof of 054d
applies verbatim with the two induced side graphs. It uses
coverage and the degree bound for unmarked rays as above,
and its tests on unions require only the listed edges. In
particular they allow unlisted edges between exclusive parts.

We use the following two prescriptions on up to nineteen rays.

* Any two can be given zero by
  [051c](../connectivity/051c-sharp-two-zeros.md).
* Any one can be selected by
  [051e](../connectivity/051e-integer-forced-zero.md).

The four marks cannot be coplanar. Adjoin the plane normal
if necessary and select it on both enlarged sides, giving
four zeros. Nor can three marks be a basis. With the fourth
zero, each side would allow at least two of the three basis
choices by the two-zero prescription, so these would overlap.

## 2. A necessary test on one side

A mark is uncovered on a side if it lies on no basis there.
Its bit can then always be switched off. The uncovered sets
of the two sides are disjoint.

Remove the uncovered marks on the current side to obtain a
covered graph. When restoring them specify all their contacts
with unmarked rays, deferring their contacts with other marks.
Write L for the strings respecting all specified marked edges
and T for the type using only these specified constraints.
T can be larger than the actual type. The **opposite** type
is contained in

    D = L ∖ T.

Indeed any actual opposite string respects all marked edges,
including the deferred ones. Its presence in T would suffice
for agreement.

Try every possible set M of marks uncovered on the opposite
side. Start from D and keep only words that remain in D under
clearing any subset of M. This gives an upper bound U on the
opposite type. Require all the following of U.

1. Each mark occurs in a word. Each pair is jointly zero in
   some word, by the two prescriptions.
2. An odd number of words have binary sum 1111 by
   [057zzbg](../even-bases/057zzbg-odd-cover.md).
3. Three words, allowing repetition, partition the marks
   outside M, each word zero on M. The alternative when
   M is empty is that all four singleton words occur.

For the third test apply the four-mark theorem of 084d §1
on the opposite covered graph, extending by zeros. Its
exceptional quartet has every singleton by the one-ray
prescription and the fact that no two can be selected
together. With fewer covered marks we always get a partition.
Pad to four if possible and use the assertion of 084d about
any three in the exceptional quartet. With at most three
vertices in the covered graph the claim is immediate.

Finally delete each unmarked ray in turn on the current side.
It must now admit a word of D by minimality. Retain the same
specified marked edges throughout. Any formerly covered rays
left outside the surviving bases are assigned in all independent
ways. The test only asks about one deletion at a time.

## 3. Restoring uncovered marks

Write u for their number on the current side. The neighbours
of each such mark among the unmarked rays form a nonempty
set at pairwise graph distance at least three. An adjacent
pair would form a basis through the mark and a pair with a
common neighbour would give a four-cycle. A four-cycle is
impossible since two distinct rays have a unique common
perpendicular. For the same reason any two of these sets
have at most one member in common. Together they must cover
every unmarked vertex of degree two in the covered graph.

For u = 0 choose all four marks including all degree-two rays.
For u = 1 choose the three covered marks and try every neighbour
set as above. Its size is at most one third of the covered
order since the closed neighbourhoods of its members are
disjoint and have size at least three. Before choosing that
set one can already exclude the covered type extended by
zero from the opposite type, and apply §2 to that upper bound.

For u ≥ 2 this side permits all zeros, by setting at most two
covered marks to zero and extending. Thus the opposite side
forbids all zeros, so it leaves at most one mark uncovered.
It must permit at least two singleton words. Indeed the three
parts in §2 must all be nonempty and their sizes add to at
most four. With u = 4 we can realise every singleton on the
current side by the one-ray prescription and switching off
the other marks, impossible.

* For u = 3 the one covered singleton is attainable, so at
  least two of the uncovered marks are singleton choices on
  the opposite side.
* For u = 2 the covered pair must be nonperpendicular. Otherwise
  give the other two zero on the opposite side. All possibilities
  for the covered pair are attainable here with the uncovered
  marks off. A full two-bit type is impossible for the same
  reason. The covered pair permits 00 and each member can be
  selected. Its type cannot have just two words, since this would
  force equality on at most sixteen rays, excluded by
  [054e](054e-equality-on-seventeen.md). Thus its type has
  three words including one or both singletons. At least one
  uncovered mark must be an opposite singleton, and both must
  be if both covered singletons occur here.

For each required opposite singleton at an uncovered mark,
its neighbour set must hit every covered colouring with all
covered marks zero. Otherwise the singleton is attained on
both sides. Try all sets as above subject to these tests,
allowing permutation of the uncovered marks.

## 4. Joining

Use the square-free covered graph generator of 054d and
[051g](../connectivity/051g-low-degree-mates.md). Enumerate
the selections meeting all bases by branching on an unmet
basis. Apply §§1–3 and path sign consistency from
[057zzaj §1](../path-signs/057zzaj-signs-and-rank.md),
both before and after restoring uncovered marks. This step
only equates signed products along paths and needs no lower
bound on the degrees. The table counts records of the
[side checker](four_sides.cpp), including the restored
neighbour sets. Omitted entries are zero.

| Side size | u = 0 | u = 1 | u = 2 | u = 3 |
|---:|---:|---:|---:|---:|
| 11 | 7 | 1 | | |
| 12 | 7 | 4 | | |
| 13 | 96 | 17 | | |
| 14 | 430 | 221 | 2 | |
| 15 | 4,099 | 1,443 | 39 | |
| 16 | 39,788 | 14,703 | 345 | |
| 17 | 375,650 | 157,902 | 4,264 | 8 |
| 18 | 4,688,155 | 1,836,111 | 66,980 | 266 |

The [join checker](four_joins.cpp) uses all 599,026 smaller
sides of order at most seventeen under all 24 permutations.
This suffices since the side sizes sum to at most 35. Equal
sizes may be tried in both orders.

Match the marked edges when known on both sides. A marked
pair with a common unmarked neighbour cannot have another
such neighbour on the opposite side. An edge known on only
one side cannot have a common unmarked neighbour on the
other either, since this would cover a supposedly uncovered
mark. Every edge still undetermined must run from a mark
uncovered on the first side to one uncovered on the second.
Try all subsets of these pairs, excluding any with a common
unmarked neighbour. Reject triangles among marks, four-cycles,
and any common word legal under the final marked edges.
Require all marked degrees at least three.

The index in the checker uses a shortcut. With the larger
side Y fixed, words of the smaller side X must respect every
edge known on Y between marks covered on X. A word of both
types already respects every edge known on either side.
Hence any word of Y legal even after adding **all** possible
undetermined edges must be absent from X.

The first count below is the number of indexed joins after
the marked tests and the word test. Assembled counts the rows
after checking degrees and all remaining squares. Zero rows
are omitted.

| Uncovered on smaller | On larger | Disjoint tests | Assembled | Pass signs |
|---:|---:|---:|---:|---:|
| 0 | 0 | 1,289,608 | 1,289,608 | 14,237 |
| 0 | 1 | 530,793 | 294,833 | 1,610 |
| 0 | 2 | 123,191 | 42,281 | 75 |
| 0 | 3 | 6,927 | 902 | 0 |
| 1 | 0 | 986,064 | 629,534 | 5,159 |
| 1 | 1 | 471,375 | 123,218 | 2,721 |
| 1 | 2 | 49,488 | 12,770 | 14 |
| 1 | 3 | 528 | 0 | 0 |
| 2 | 0 | 90,894 | 43,824 | 143 |
| 2 | 1 | 5,059 | 1,110 | 2 |
| 3 | 0 | 2,249 | 1,917 | 38 |
| Total | | 3,556,176 | 2,439,997 | 23,999 |

Apply path sign consistency to the assembled graphs and the
squared-cosine interval test of 054d at depth eleven to every
remaining row. All 23,999 remaining rows fail the interval
test. This proves the theorem.

## 5. Reproduction

Run here with assertions enabled. A side row contains its size,
the number of records, and the neighbour masks. Each record
then gives the mark mask, T and L. In each type the bit indexed
by a word is one exactly when that word occurs, with the marks
in increasing vertex order from the low bit. The last u vertices
are the uncovered marks.

```sh
set -eo pipefail
c++ -std=c++20 -O3 -march=native -DKS_ENUM18 ../connectivity/low_degree_mates.cpp -o /tmp/cogen
c++ -std=c++20 -O3 -march=native four_sides.cpp -o /tmp/sides
c++ -std=c++20 -O3 -march=native four_joins.cpp -o /tmp/joins
c++ -std=c++20 -O3 -march=native three_separation.cpp -o /tmp/verify
/tmp/cogen --list 18 | /tmp/sides 0 >/tmp/s0
/tmp/cogen --list 17 >/tmp/covered17
for u in 1 2 3
do
    /tmp/sides "$u" </tmp/covered17 >"/tmp/s$u"
done
/tmp/joins /tmp/s0 /tmp/s1 /tmp/s2 /tmp/s3 | /tmp/verify --glued | sort | uniq -c
```
