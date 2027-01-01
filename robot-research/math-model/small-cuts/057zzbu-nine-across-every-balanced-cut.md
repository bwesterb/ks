# Nine pairs across every balanced cut through order 31

**Theorem, partly computer-assisted.** Split a real KS family
of at most 31 distinct rays in dimension three into two disjoint
parts of at most sixteen each. There are **at least nine crossing
perpendicular pairs**, counting all pairs in bases too.

Here are the resulting requirements by number k of crossing
bases. The total number of bases is unrestricted.

| k | Further crossing pairs required | Crossing pairs required |
|---:|---:|---:|
| 0 | 10 | 10 |
| 1 | 7 | 9 |
| 2 | 5 | 9 |
| 3 | 3 | 9 |
| 4 | 1 | 9 |
| ≥ 5 | 0 | 2k |

The first row is [084c](../spherical-mixtures/084c-nine-crossings.md),
the second [057zzbs](057zzbs-one-crossing-basis.md), the fourth
[057zzbt](057zzbt-three-crossing-bases.md), and the fifth
[057zzbr](057zzbr-nine-pairs-with-four-bases.md). The last follows
since no two bases share an edge. This note proves the third row,
finishing the improvement from [084d](../spherical-mixtures/084d-seven-across-every-balanced-cut.md)
and [057zzbo](057zzbo-eight-crossings-through-thirty-one.md).
As in those notes, the pairs across a disjoint cut are distinct
from the rays common to two overlapping sides.

**Consequence at equality.** With nine pairs, any vertex whose
opposite part has at most fifteen rays has at least as many
neighbours inside its part as across the cut. Move just that
vertex and apply the theorem. In particular every degree-three
vertex of this kind has at most one neighbour across the cut
and cannot be the singleton in a crossing basis.

## 1. Two centres and four extras

Suppose there are two crossing bases and only eight crossing
pairs. Take a ray-critical subfamily. By 057zzbo all eight
pairs survive, hence both bases survive. Every vertex now
lies in a basis and has degree at least three. As before call
the singleton in a crossing basis its centre. Write the four
crossing edges outside those bases, called extras, as x_i in B
perpendicular to y_i in A, i = 1,2,3,4.

**The two centres are distinct.** Otherwise take the common
centre p in B. Copy p onto A with both crossing bases.
B without p is covered if p was uncovered. Use a proper
three-colouring of B, removing p first if uncovered, by
[073](../three-colours/073-seventeen-to-need-four.md). Use its
classes as three KS selections, restoring an uncovered p
at zero. Each class omitting p must select the B endpoints
of at least two extras. Otherwise on the enlarged A we can
give p and one y endpoint zero by
[051c](../connectivity/051c-sharp-two-zeros.md), giving a
colouring of the whole family. A class containing p needs
at least one extra by the one prescription of
[051e](../connectivity/051e-integer-forced-zero.md).
This needs at least five extras.

Call the two centres c,d. Copy each onto the opposite part,
giving enlarged sides A′,B′. A **reduced** side keeps the
original internal pairs and bases together with the crossing
bases completed there by incoming copies, including their
edges. A copy has degree two and its bit is one minus the
sum of its mates' bits. A **full** side imposes all geometric
constraints on its rays.

Use these orientations, with K denoting the number of copies
added to A. In the mixed case take A at least as large as B.

| K | Copies on B′ | Maximum size of A′ | Maximum size of B′ |
|---:|---:|---:|---:|
| 1 | 1 | 17 | 16 |
| 2 | 0 | 18 | 16 |

We always have |A′| + |B′| ≤ 33. At |A′| = 18, B′ therefore
has at most fifteen rays.

At least three **distinct noncentres** of A occur among the
y_i. Otherwise copy at most two noncentres onto B′. Any extra
with y_i a centre is already covered on B′. This gives
agreement by [057zzbj](057zzbj-five-shared-rays.md), since
there are at most four common rays and every constraint
occurs on a side of size at most eighteen. The same argument
shows **at most one extra** touches any centre, since otherwise
at most two more y_i need copying. In particular there is at
least one distinct noncentre endpoint on each side.

**Each extra is necessary.** If dropping one still leaves an
uncolourable list, this list is ray-critical on the same rays,
since each vertex deletion worked even with the extra. There
remain seven specified crossing edges. Apply the two proofs
of the seven-edge exclusion, as follows.

* When |A′| ≤ 17 there is room on A′ for one more copy
  and on B′ for two. If one of the three remaining extras
  touches a centre, copy the y endpoints of the other two.
  If two extras share an endpoint, copy that endpoint and
  the y endpoint of the remaining extra. Either way 057zzbj
  applies. Thus the three remaining extras are a matching
  disjoint from the centres, precisely the setting of
  [057zzbn §§2–4](057zzbn-eight-crossing-pairs.md).
* When |A′| = 18 we have the orientation of 057zzbo for k = 2,
  where repetition of the x endpoints is allowed.

Both proofs work with the dropped pair omitted. They keep
all original internal constraints, and use prescriptions
valid even on the full sides. The copying arguments allow
omitted constraints between exclusive rays, the remaining
extras still lie in no geometric triangle, and the geometric
tests use only the retained edges. Their checks give no
solution in either case.

## 2. Words and deletion tests

The marks on each side are c,d and its own endpoints of the
extras. For a selection of the reduced side record the two-bit
centre pattern p and the set of indices of extras whose
endpoints are selected there. Include repeated occurrences.
Two words are compatible if their centre patterns agree and
their extra sets are disjoint. A compatible pair suffices for
a colouring.

Close each word set upward on the extra indices, so a word
(p,S) also gives (p,R) for R containing S. This cannot create
compatibility because the original words have smaller extra
sets. Write T for the closed set from one side. The opposite
closed set must be contained in

    D(T) = { (p,R) | (p,{1,2,3,4} ∖ R) is absent from T }.

Indeed the right side is exactly the set of words incompatible
with every word in T.

The following tests are necessary on either reduced side.

1. Its centre patterns include 00 and at least three distinct
   words. The first is by 051c on the full side. For the second,
   [057zzbp](057zzbp-affine-colourings.md) on the original part,
   followed by the extension formula on copies, puts all pairs
   of squared projections on c,d in the real affine span of the
   allowed patterns. Two distinct rank-one projectors are linearly
   independent modulo the identity in dimension three. Indeed
   their span kills a common perpendicular and neither projector
   is a multiple of the other.
2. Every selection meets the marks. An all-zero word would glue
   to any opposite word with centre pattern 00.
3. D(T) admits at least three centre patterns and allows zeros
   simultaneously at any two of the six positions, by test 1
   and 051c on the opposite side.
4. Every distinct noncentre endpoint is selected in some word
   whose extra set is minimal under inclusion for its centre
   pattern. Drop one of the extras at this endpoint. Some
   compatible pair for the dropped list must clash solely at
   that extra. Replacing the selection on the current side by
   one with a minimal subset of the selected extras must keep
   the endpoint selected, or the whole family is colourable.
5. On deleting any noncentre a word outside T appears, setting
   deleted endpoint bits to zero. A colouring after deletion
   supplies a compatible opposite word, which would otherwise
   have worked with the original side too.

The [shared helpers](two_crossing.hpp) first use only the
distinct noncentre endpoints as extra positions. Both the
minimality and deletion tests can be performed at this stage.
For any fixed centre pattern, extras incident to a centre
on this side have fixed bits. Inclusion of extra sets is
therefore exactly inclusion of the sets of distinct noncentre
endpoints selected, even with repeated endpoints. To test
minimality of a position, check whether turning its bit off
can leave the upward set.

Assign four extra slots to these endpoints in all nondecreasing
orders, using each at least once and allowing one slot at a
centre originally on this side. To expand the upward type,
keep a physical endpoint if **all** its slot indices are
present. If a centre has an extra slot and its centre bit is
one, the slot must be present. Thus the expanded word sets
are precisely the required upward closures. Test 3 can now be
applied. It needs only absence tests in T. To set two extra
positions zero in D(T), some centre pattern must lack the word
using just these two positions in T. Likewise to set a centre
and an extra zero, some pattern omitting the centre must lack
the word using just that extra. Zero on both centres already
follows for D(T) by test 2.

## 3. Two short tests from proper colourings

Every B′ has at most sixteen rays. Remove any uncovered
centres on its reduced list, take a proper three-colouring
of the remaining covered set by 073, then restore the removed
centres at zero in all three selections. This works even if
the full list contains more edges than the reduced list.
Each x_i is now selected at most once among the three classes.
Each copy on B′ is selected exactly once.

For a proposed set Y of y endpoints let f(p) equal

* zero if pattern p is absent from A′,
* one if some member of Y is selected by every A′ selection
  with centre pattern p, and p occurs,
* two otherwise.

For each B′ class of pattern p the y endpoints across its
selected extras must meet every A′ selection of pattern p.
This uses at least f(p) extras. The centre patterns of
the three classes are either 00,10,01 or two occurrences of
00 and one other pattern, possibly 00 again. It follows that

    min(f(00)+f(10)+f(01), 2f(00)+min_p f(p)) ≤ 4.

This is useful in generating A′ of size eighteen. The test
still works with all of A as a preliminary superset of Y.

There is a second shortcut at |A′| = 17 with one centre
d uncovered in the reduced list. We must have K = 1 with
the other centre c a copy on A′ and d a copy on B′.
Delete d from A′. Every selection of the remaining core
extends by d = 0. Among the three B′ classes two omit d.
One of these two has c = 0 and the other has c = i for
i = 0 or 1. Hence among the distinct noncentre y endpoints
there must be two sets meeting respectively

* every core selection with c = 0,
* every core selection with c = i.

Indeed, take the endpoints across extras selected by each
class, discarding d since it is zero here. With four
distinct noncentre endpoints the two sets are disjoint.
With three they intersect in at most one place, since two
shared endpoints would use all four slots on just two rays.
The sets can always be enlarged to cover all the endpoints
without increasing their intersection. This tests each
candidate c and endpoint set before restoring d.

## 4. Reduced sides through seventeen

Use the [side checker](two_crossing_sides.cpp). Every
noncentre is covered and any vertex of degree less than
three must be a mark. A centre has at least one neighbour
unless incident to an extra, since it loses at most the two
contacts to its mates apart from extras. Each copy is
covered and has degree two. Two copies on one side are
nonadjacent there.

Remove the u uncovered centres and use the covered graph
stream of [051g](../connectivity/051g-low-degree-mates.md)
for the remaining core. For u positive the old marks must
meet every core selection, since the removed centres can
all be assigned zero. Restore u as in 057zzbn §3, using all
old neighbour sets at pairwise distances at least three,
including the empty set. When u = 2 take them in either
fixed sorted order, with intersection of size at most one.
Allow an edge between the two new centres only with disjoint
neighbour sets and no edge between those sets.

At order seventeen, u = 1, use also the second shortcut
of §3. Since A has size sixteen and B at most fifteen,
moving any one original vertex from A to B shows its
internal degree in A is at least two by 057zzbo and global
minimum degree three. Thus d has at least two core neighbours
since it is uncovered, and both mates of c have degree at
least three after adding c.

Choose marks and centres as in §§1–2. Include all vertices of
degree below three and make the restored vertices centres.
Try every admissible designation of the incoming copies.
Use the word tests of §2 and the path signs of
[054d](054d-balanced-three-ray-cuts.md).

Counts give records by number of incoming copies. A record
with either centre available as the single copy contributes
both ways in that column. These include all mark counts
used in generating B′. At joining, A′ needs at least five
distinct marks by §1.

| Side size | u | No copy | One copy | Two copies |
|---:|---:|---:|---:|---:|
| ≤ 16 | 0 | 6,920,779 | 1,495,393 | 30,804 |
| ≤ 16 | 1 | 1,006,287 | 9,938 | 0 |
| ≤ 16 | 2 | 716 | 0 | 0 |
| 17 | 0 | 0 | 10,397,460 | 175,675 |
| 17 | 1 | 0 | 55,796 | 0 |

## 5. The side of order eighteen

Here A has sixteen rays and both centres are copies. Use the
[eighteen-ray checker](two_crossing_eighteen.cpp). Remove the
u vertices of A uncovered internally. These must all be mates,
so u ≤ 4. As in 057zzbt §4 generate their graph up to
isomorphism. They must be partitionable into at most two
singletons or adjacent pairs. For each covered core of order
16−u, restore their core neighbours using the distance,
intersection and first-moved-vertex tests there.

Every vertex of A has internal degree at least two by the
same move argument as in §4. Every core vertex of final
internal degree two must be a y endpoint since a mate pair
cannot already belong to an internal basis. Choose two
distinct edges of A outside triangles as the mate pairs,
covering the u restored vertices.

Form the reduced centre bits on each selection of A by the
formula of §1. Test the patterns and §3 before choosing
the three or four distinct y endpoints, then §3 with those
choices. Apply the remaining tests of §2 and path signs
on A and A′. For the deletion test include both copies
in the graph with their bases, so deleting a mate still
retains its copy.

Here the graph counts precede the choice of mate pairs.
Each record includes a choice of mate pairs and endpoints.

| u | Graphs on A | Records on A′ |
|---:|---:|---:|
| 0 | 395,380 | 120,500 |
| 1 | 2,830,471 | 562,158 |
| 2 | 11,865,704 | 907,912 |
| 3 | 21,388,045 | 181,228 |
| 4 | 16,630,870 | 28 |

## 6. Joining

Use the [joining checker](two_crossing_join.cpp). Group B′
records by their expanded types T. For each of the four centre
patterns a type gives an upward family on the four extra
positions. There are 168 such families, obtained by testing
all subsets of the sixteen masks. For each pattern and
each bound store a bitset of B′ groups whose family lies
in that bound. Given an A′ type U, intersect the four bitsets
with bounds given by D(U). This finds exactly the groups
admitting no compatible word.

For K = 1 match the incoming copy on A′ with the original on
B′, and vice versa. For K = 2 try both centre orders. Always
try all 24 permutations of the extras, even with repeated
endpoints. As in 057zzbt §5 check the fifteen distances on
pairs of positions, then identify the centres and add the
four extras. Impose the size and orientation conditions,
reject any triangle through an extra and reject squares.
Finish with path signs and squared-cosine intervals at
depth eight.

The joins column counts ordered pairs passing the word test,
before orienting by size in the mixed case. The next column
counts those passing distances and size. All these pairs
passed the extra-triangle test. No candidate survives.

| A′ | K | A′ records | Joins | Distances and size | No square | Signs | Intervals |
|:---|---:|---:|---:|---:|---:|---:|---:|
| ≤ 16 | 1 | 1,442,029 | 16,939,268,452 | 12,708 | 12,708 | 0 | 0 |
| ≤ 16 | 2 | 30,618 | 2,651,996,351 | 3,737 | 3,737 | 0 | 0 |
| 17 covered | 1 | 9,975,772 | 115,491,997,115 | 319,878 | 313,014 | 88 | 0 |
| 17 covered | 2 | 174,471 | 12,390,366,554 | 106,587 | 106,583 | 5 | 0 |
| 17 uncovered | 1 | 55,796 | 1,363,038,736 | 7,098 | 7,098 | 0 | 0 |
| 18 | 2 | 1,771,826 | 15,797,842,985 | 94,378 | 94,330 | 147 | 0 |

Run here using one machine for the binary records. Use a
C++20 compiler and keep assertions enabled. A warning about
the renamed unused entry point of 054d is harmless. Each
joining command should have empty standard output. The
counts go to standard error. The 17-ray side runs separately
with zero or one uncovered centre.

```sh
set -eo pipefail
c++ -std=c++20 -O3 -march=native -DKS_ENUM18 ../connectivity/low_degree_mates.cpp -o /tmp/cogen
c++ -std=c++20 -O3 -march=native two_crossing_sides.cpp -o /tmp/two-sides
c++ -std=c++20 -O3 -march=native two_crossing_eighteen.cpp -o /tmp/two-eighteen
c++ -std=c++20 -O3 -march=native two_crossing_join.cpp -o /tmp/two-join
/tmp/cogen --list 17 >/tmp/covered17
for u in 0 1 2
do
    /tmp/two-sides "$u" 3 16 </tmp/covered17
done >/tmp/two-records
/tmp/two-join /tmp/two-records 16 </tmp/two-records
for u in 0 1
do
    /tmp/two-sides "$u" 17 17 </tmp/covered17 | /tmp/two-join /tmp/two-records 16
done
/tmp/two-eighteen </tmp/covered17 | /tmp/two-join /tmp/two-records 15
```
