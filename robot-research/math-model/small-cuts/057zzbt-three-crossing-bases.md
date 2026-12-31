# Three crossing bases need three further pairs

**Theorem, partly computer-assisted.** Split a real KS family
of at most 31 distinct rays in dimension three into two disjoint
parts of at most sixteen each. If exactly three bases cross the
cut, at least **nine perpendicular pairs** cross, including the
six pairs supplied by those bases.

Together with [084d](../spherical-mixtures/084d-seven-across-every-balanced-cut.md),
[057zzbr](057zzbr-nine-pairs-with-four-bases.md) and
[057zzbs](057zzbs-one-crossing-basis.md), this leaves only
**two crossing bases** for equality in the general eight-pair
bound [057zzbo](057zzbo-eight-crossings-through-thirty-one.md).

## 1. Orientations and copies

Assume exactly eight pairs cross. Take a ray-critical subfamily.
All crossing edges survive by 057zzbo, so the three crossing
bases survive too. Every ray now belongs to a basis and has
degree at least three. Each part has at least seven rays by
[048](../frame-budget/048-averaging-base-frames.md).

Call the singleton ray in a crossing basis its centre. Denote
the other two crossing edges, called extras, by x_i in B
perpendicular to y_i in A for i = 1,2.

The three centres are distinct. Otherwise copy each centre to
the opposite part, then copy one endpoint of each extra to
the other part. At most four copies suffice, and both sides can
stay within eighteen rays. At most two copies have prescribed
destinations and there is room for at least five copies in
total. This would give agreement on all common rays by
[057zzbj](057zzbj-five-shared-rays.md), a contradiction.

Copy the three centres to the opposite parts, calling the
enlarged sides A′ and B′. Write K for the number of copies
added to A. Up to exchanging sides we have these cases.

| Mode | K | Size of A | Maximum size of B | Maximum size of A′ | Maximum size of B′ |
|---:|---:|---:|---:|---:|---:|
| 0 | 3 | 16 | 15 | 19 | 15 |
| 1 | 3 | 7–15 | 16 | 18 | 16 |
| 2 | 2 | 7–16 | 15 | 18 | 16 |
| 3 | 1 | 16 | 15 | 17 | 17 |

Use two lists on each enlarged side as in 057zzbr.

* The **full list** has all perpendicular pairs and bases there.
* The **reduced list** has all internal constraints of the
  original part and the crossing bases completed by incoming
  copies, including their edges. A copy has degree two in
  this list. Its bit is one minus the sum of its mates' bits.

Agreement on the three centres and avoiding simultaneous
ones on each extra are sufficient for gluing, even with
the reduced lists.

In modes 1–3 every extra avoids the centres. A centre at one
end would already cover that extra, leaving only one further
copy needed and room for it. Similarly y₁,y₂ are distinct,
since one copy onto B′ would suffice otherwise. In mode 3
x₁,x₂ are also distinct. Still in modes 1–3 no basis consists
of three centres or of two centres and one y_i. Indeed, copy
both y_i onto B′ when its size is at most sixteen. Otherwise
copy one y_i onto B′ and the x endpoint of the other extra
onto A′. Either way we have five common marks, among which
a basis is excluded by [057zzbl](057zzbl-five-free-marks.md).
When B′ has at most sixteen rays this excludes any basis
among the five A′ marks, the three centres and y₁,y₂.

In mode 0 a basis through two centres and a y_i would be a
crossing basis with centre in A, impossible. Here x_i can
itself be a centre, and repetition is allowed on either side.

**Each extra is necessary.** In modes 1–3 after dropping one
extra copy the y endpoint of the other onto B′ and use 057zzbj.
For mode 0 use the k = 3 proof of 057zzbo. To specify why it
applies, if dropping one extra leaves an uncolourable list,
that list is still ray-critical on the same vertices, since
every vertex deletion worked even with the extra. It already
has the orientation of 057zzbo §1. The remaining y cannot
be a mate in any of the crossing bases by the four-copy
argument there. All internal pairs and bases are retained.
The prescriptions on the enlarged sides and the four-copy
theorem allow further geometric contacts, as do the sign
tests. Thus the k = 3 checks of 057zzbo §§2–4 apply as
written with the dropped pair omitted. They give no solution.

## 2. A test on five bits

Use three low bits for the centres, then two bits for the
endpoints of the extras, allowing repetition. Compatible
words agree on the centres and have no common one among
the last two bits. For any set T of words let D(T) consist
of all words incompatible with every member of T. Let T_A,
T_B be the reduced word sets. In particular T_A lies in
D(T_B) and vice versa.

All these tests persist under enlarging a word set.

1. P requires each position to be selectable and any two
   positions to admit simultaneous zeros. It holds for both
   full lists by [051e](../connectivity/051e-integer-forced-zero.md)
   and [051c](../connectivity/051c-sharp-two-zeros.md).
2. O requires 11111 to be the binary sum of an odd number
   of words. It holds for the full lists through eighteen by
   [057zzbg](../even-bases/057zzbg-odd-cover.md) and both
   reduced lists in all cases. For the latter apply 057zzbg
   on the original parts and extend by the formula for a
   copy. Equivalently every binary linear functional takes
   its value at 11111 somewhere on the word set, by testing
   containment in its affine span.
3. On any three positions corresponding to three distinct
   rays which are not a basis, the reduced words show at
   least four patterns. Use the affine-span proof of 057zzbr
   §2, which applies to any three original or copied rays
   on a side whose original part has at most sixteen rays.

Write D = D(T_B). Let L allow exactly words obeying the
reduced pairs and bases of B′ among the three centres. Define
L′ by also imposing every extra whose x endpoint is a centre,
now interpreted as a condition on an A′ word. Require the
following on the [B′ records](three_crossing_small.cpp).

* D passes P and O, and the third test above on triples of two
  centres and one y_i. Apply it on the three centres unless
  they form a basis, and on all ten triples if in modes 1–3
  with B′ of size at most sixteen.
* D ∩ L′ passes P, and O except in mode 0. It contains all
  full A′ words. In particular some legal centre word is
  absent in T_B since y₁,y₂ can be zero together.
* For each extra some word of T_B and some word of D ∩ L
  agree on the centres and collide only on this extra, by
  dropping the extra.
* Delete any noncentre in B′. Some resulting word is compatible
  with some member of D ∩ L′. Set a deleted endpoint bit
  to zero. Ray criticality supplies this pair of words since
  all full A′ constraints survive the deletion.

## 3. Generating B′

Only original centres can be uncovered by bases in the
reduced list. Each of them has a neighbour there unless
incident to an extra, by the minimum degree bound. Every
vertex of degree below three is a centre or an extra endpoint.
In particular each incoming copy is a degree-two centre in
a basis.

Start with all covered graphs as in 057zzbr §3. Restore the
u uncovered centres as there, allowing empty neighbour sets
and retaining the degree conditions just described. Choose
the three marks for centres including all restored rays,
then the two extra endpoints in nondecreasing order. Test
the words of §2 and the path signs of
[054d](054d-balanced-three-ray-cuts.md).

These are B′ records summed over the permitted orders, before
ordering the centre and extra labels.

| Mode | u = 0 | 1 | 2 | 3 |
|---:|---:|---:|---:|---:|
| 0 | 111,627 | 23,948 | 464 | 4 |
| 1 | 926,839 | 209,086 | 4,840 | 7 |
| 2 | 367,035 | 62,186 | 213 | 0 |
| 3 | 441,209 | 28,193 | 0 | 0 |

## 4. Generating A

Use the [A checker](three_crossing_large.cpp). As in 057zzbr
§4 remove the u vertices U uncovered by internal A bases,
leaving a covered core. Since all U are on crossing bases,
u ≤ 3+K. Assigning each vertex to one such basis partitions
U into at most three singletons or adjacent pairs. Generate
the possible graphs on U up to isomorphism as in 057zzbr,
using this partition condition and forbidding triangles
and squares. Attach the core neighbours by the same symmetry
and distance tests as there.

In modes 0,2,3 moving any one vertex from A to B keeps both
sizes at most sixteen. By 057zzbo this implies its internal
degree is at least its crossing degree. Every vertex therefore
has internal degree at least two by the global degree bound.
In particular an original centre serving as a mate in j
crossing bases needs internal degree at least 2+j. In mode 1
every vertex of U has at least its internal mate. If of
internal degree one, it must be a y_i since only one crossing
basis can use this edge. In all modes a core vertex of final
internal degree two is an original centre or a y_i, as both
its edges lie in an internal basis.

Choose K distinct edges of A outside triangles as the mate
pairs, and choose 3−K original centres. These choices must
cover U. Obtain all reduced words from selections on A,
formed by extending core selections by all independent
choices on U avoiding the selected core neighbours.

For fast filtering let T be the upward closure of T_A under
turning on extra bits. Then D(T) = D(T_A), and D(T_B)
is itself upward closed. For each centre word an upward
set on two extra bits has six possibilities. Store a table
of 6⁸ entries, initially marking D(T_B) for every permutation
of each B′ record respecting which centres must be copies.
Include both orders of the extra bits. Close this table
downward by inclusion. Retain T only if

* T and D(T) pass P and O, and T passes the third test
  of §2 on two centres and one extra bit,
* for each extra some words of T and D(T) agree on the
  centres and collide only on this extra.

To use the table before choosing y₁,y₂, intersect all A
selections attaining each centre word. For a candidate y_i
these intersections say precisely where the i-th bit is
forced among attained centre words. Both the attained words
and these two forced sets are readable from T. Tabulate
which such triples can still pass, also using just the first
forced set, or an upper bound on the union of both. The
remaining entry per centre word in T says whether y₁,y₂
can both be zero. All eight centre words together are
impossible since x₁,x₂ can both be zero on B′.

Delete each noncentre in A. Some resulting reduced word must
lie outside T. Otherwise the compatible B′ word obtained
after deletion would already be compatible with an original
A′ word using at most the same extras. As before a deleted
endpoint contributes zero. If a mate is deleted, its copy
can now take either bit when the other mate is absent. Allow
all subsets of these optional choices. Test path signs on
both A and A′.

The graph column counts neighbourhood assignments before
choosing the mate pairs. A record includes all chosen labels
that pass the side tests.

| Mode | Size of A | Graphs on A | Records on A′ |
|---:|---:|---:|---:|
| 0 | 16 | 213,055,916 | 1,121,496 |
| 1 | 7–15 | 35,715,137 | 174,554 |
| 2 | 7–15 | 29,414,124 | 572,916 |
| 2 | 16 | 242,645,086 | 3,973,510 |
| 3 | 16 | 165,341,005 | 4,812,660 |

## 5. Joining

Use the [joining checker](three_crossing_join.cpp). Group
ordered B′ records by D and join to an A′ record when T ⊆ D.
Let d_A,d_B be the distances between two marked positions
in the two reduced graphs. Assign weight zero to centre
positions and one to extra positions. For positions i,j
we require

    d_A + d_B + weight(i) + weight(j) ≥ 5.

Indeed the two paths concatenate via the common centres
or the corresponding extra edges to give a closed trail.
Different reduced sides list disjoint edges, and each
extra edge is separate. This still works for repeated
marks, using a path of length zero. A shorter closed trail
in a simple graph is a triangle or a square. A triangle
through an extra is impossible. A triangle using both
reduced sides would be an unlisted crossing basis, also
impossible since every crossing basis has all three edges
on one side.

Identify the centres and add the extras. Check for triangles
through extras and for squares, then apply path signs and
the squared-cosine interval test at depth eight as in 054d.

Every candidate passing the distance test also passed the
extra-triangle and square checks. Counts use all orderings
of the B′ marks allowed above.

| Mode | Size of A | Joins | Pass distances | Pass signs | Pass intervals |
|---:|---:|---:|---:|---:|---:|
| 0 | 16 | 195,114,317 | 24,099 | 357 | 0 |
| 1 | 7–15 | 165,949,063 | 837,065 | 89,000 | 0 |
| 2 | 7–15 | 506,697,143 | 6,541 | 0 | 0 |
| 2 | 16 | 4,273,508,568 | 440,135 | 32,338 | 0 |
| 3 | 16 | 6,164,923,459 | 158,464 | 29 | 0 |

Run here with assertions enabled. A zero order argument
for the A checker means orders seven through fifteen. The
five joining commands should each have empty standard output.
The tables go to standard error. As in 057zzbj, compilation
can warn about the renamed unused main function.

```sh
set -eo pipefail
c++ -std=c++20 -O3 -march=native -DKS_ENUM18 ../connectivity/low_degree_mates.cpp -o /tmp/cogen
c++ -std=c++20 -O3 -march=native three_crossing_small.cpp -o /tmp/three-small
c++ -std=c++20 -O3 -march=native three_crossing_large.cpp -o /tmp/three-large
c++ -std=c++20 -O3 -march=native three_crossing_join.cpp -o /tmp/three-join
/tmp/cogen --list 17 >/tmp/covered17
for u in 0 1 2 3
do
    /tmp/three-small 0 15 "$u" </tmp/covered17
done >/tmp/small0
for u in 0 1 2 3
do
    /tmp/three-small 1 16 "$u" </tmp/covered17
done >/tmp/small1
for u in 0 1 2
do
    /tmp/three-small 2 16 "$u" </tmp/covered17
done >/tmp/small2
for u in 0 1
do
    /tmp/three-small 3 17 "$u" </tmp/covered17
done >/tmp/small3
/tmp/three-large 3 16 /tmp/small0 </tmp/covered17 | /tmp/three-join 3 /tmp/small0
/tmp/three-large 3 0 /tmp/small1 </tmp/covered17 | /tmp/three-join 3 /tmp/small1
/tmp/three-large 2 0 /tmp/small2 </tmp/covered17 | /tmp/three-join 2 /tmp/small2
/tmp/three-large 2 16 /tmp/small2 </tmp/covered17 | /tmp/three-join 2 /tmp/small2
/tmp/three-large 1 16 /tmp/small3 </tmp/covered17 | /tmp/three-join 1 /tmp/small3
```
