# Six choices through thirty rays need an interior

**Theorem, computer-assisted.** Suppose a family of at most
thirty distinct real rays in dimension three is uncolourable
with every perpendicular pair and geometric basis imposed.
If six independent rays meet all but one geometric basis F,
**at least one of the six has all three coordinates nonzero
in F**.

This excludes the form of equality in
[097a](097a-six-is-sharp-with-all-bases.md) through thirty
rays. In particular at least one axis has exactly one blocker
among the six. The result uses all geometric bases.

## 1. Counting pairs among six choices

Call the six choices S and the axes of F the three axis rays.
We can pass to a ray-critical uncolourable subset. In it S
still hits all bases except F, which therefore is still present.
All six choices have to remain by
[064zzh](../island-skeleton/064zzh-six-for-one-miss.md).
Every ray in the subset is in a basis by criticality.

Here is a count by hand, valid at any order N and allowing
interiors among the six. Write T for the number of bases.
Let b(y) count the neighbours of y in S. For y outside S this
is at least one since each axis must be blocked and every
other ray is in a hit basis. Write a for the number of pairs
in S with absent common perpendicular and f for the number
of perpendicular pairs between S and its complement outside
the bases. Then

    N + 11 − 2T = a + f + Σ_{y outside S} binom(b(y)−1,2).      (1)

Indeed Σ binom(b(y),2) = 15−a by uniqueness of the common
perpendicular. Also Σ b(y) = 2(T−1)+f since each hit basis
uses one member of S and gives two different pairs. Subtract
the latter identity from the former and add N−6.

This gives T ≤ 20 through order thirty and a budget for all
extra pairs incident to S.

## 2. Four octants, six edges

Assume every member of S blocks an axis. Use F as coordinates.
In each plane perpendicular to an axis we must have one
blocker of each sign by
[064p](../island-skeleton/064p-blockers-by-octants.md).
Every basis disjoint from F has one blocker and two interiors.
Call it a side. Each blocker has at least one side. Otherwise
the closed octant selection of 064p §1 using its axis and
matching its sign would meet every basis, including any
through that blocker and the axis.

A basis other than F meeting an axis contains that axis, a
blocker in its plane, and the blocker's perpendicular mate
there. A blocker occurs in at most one such basis. Call this
the old pair at the blocker when present. Its mate cannot be
a blocker, and cannot occur in a side. Let q count the old
pairs. These describe all rays with a zero coordinate, namely
the axes, the six blockers and q distinct mates.

Name the four projective octants 0,1,2,3 by which coordinate
has sign different from the other two, using 0 for all alike.
The two interiors in a side have octants at the ends of one
edge of the complete graph on the four octants. For instance
in plane 1 the blocker (0,1,x) has interiors of the form

    (w,−x,1),     (w′,−x,1),      ww′ = −(1+x²).

Thus its edge is 01 for x negative or 23 for x positive.
In general the plane is the exclusive-or of the endpoints.
We have **one blocker per edge**, regardless of multiplicity.

In octant h an interior can belong to at most one side at
each of the three incident edges. When it belongs to at least
two sides record the set of those edges as a block. Each pair
of incident edges can occur together in at most one block by
uniqueness of the common perpendicular. At h we therefore
choose any subset of the three possible two-element blocks
or the single three-element block alone.

This gives nine options per octant. Permuting and reflecting
coordinates gives all permutations of the octants. Indeed
permutations fix 0 and permute the others, while sign changes
are transitive. [octant_blocks.py](octant_blocks.py) keeps
the least sorted block list under these permutations. We
can compare just the blocks since each pair of edges determines
its common endpoint. This leaves 351 lists.

## 3. From blocks to bases

[side_frames.cpp](side_frames.cpp) works with one block list
and T. At an edge choose an arbitrary partial matching between
its incident blocks from opposite ends. Such a match puts
the two repeated interiors in a single side. Give each
unmatched block a side with a fresh interior. Add any number
of sides with two fresh interiors, using at least one side
in total at that edge. Choose independently whether the old
pair is present. If p is the sum of block sizes minus one
per block, the count of distinct interiors is

    n = 2(T−1−q) − p,          N = n+9+q.

In particular n ≤ 21, and every interior has multiplicity
at most three. We use N ≥ 26 by
[048f](../frame-budget/048f-twenty-five-rays.md), T ≥ 12 by
[056x](../base-types/056x-twelve-through-thirty.md), and
r(x) ≤ T−10 by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md),
where r counts basis multiplicity. Also r(x) ≤ 6 since the
degree sum in any basis is at most N−12 and each ray has
degree at least three. This degree bound and n ≥ 15 follow
from [047f](../interior/047f-fourteen-interiors.md).

Add all basis pairs and every remaining contact to an axis.
No square or further triangle is possible. Use the same
initial conditions as [092](../eight-off/092-nine-off-a-frame-at-fifteen.md)
§§2,4, with r(x)+r(y) ≤ T−8 at every perpendicular pair
by [092b](../eight-off/092b-perpendicular-multiplicities.md).
In particular, on each basis the sum of multiplicities is
at most T−6 by [057zj](../large-stars/057zj-eight-off-frame.md),
improved to T−7 for T ≥ 15 by 092.

## 4. Remaining contacts

Use the [092 solver](../eight-off/run.py) unchanged. All axes
are present here. For clarity these are the tests needed in
all nine runs.

* At a ray x count k(x) by charging r(y)−1 per mate y and
  r(y) per extra neighbour. Reserve one extra neighbour at
  a private ray or one with at most one shared mate by
  [046f §1](../winner-backup/046f-both-mates-and-high-rays.md).
  Reserve two when r(x) = T−10 and all mates are private, by
  [089](../ten-bases/089-no-forced-one-on-25.md) as in 092.
  Use r(x)+k(x) ≤ T−6 by
  [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
  and k(x)+k(y) ≤ T−4 on each extra pair xy by
  [051l](../connectivity/051l-quadrant-switches.md).
* Keep the degree-sum bound, the side counts of
  [056v §4](../base-types/056v-two-nonorthogonal-high-stars.md),
  the projection groups of 051l at the three axes and the
  signed log order of
  [047d](../interior/047d-orders-of-signed-log-ratios.md).
  The projected group counts support five occurrences per
  interior, so three is within range. The special code for
  multiplicity T−9 never applies.
* The only possible extra pairs left are two interiors of
  distinct octants, or an interior and a plane ray of
  compatible sign. An independent set meeting all bases
  needs a new edge within it. Branch on a short such list or
  one of possible neighbours needed for a degree reservation,
  as in 092 §4. In all runs no terminal graph reaches the
  interval test.

## 5. Reproduction

In this directory with Bash, Python 3 and a C++20 compiler,
with assertions enabled,

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/six.XXXXXXXX")
python3 -B side_build.py "$w"
python3 -B octant_blocks.py > "$w/blocks"
for t in {12..20}
do
    "$w/sides" "$t" stream < "$w/blocks" | "$w/run$t"
done
~~~

Records count initial graphs sent to the contact solver,
including repeated presentations. Nodes include rejected
nodes. Rows count those that branch.

| T | Records | Nodes | Rows | Unresolved |
|---:|---:|---:|---:|---:|
| 12 | 4,008 | 6,880,411 | 4,454,419 | 0 |
| 13 | 191,666 | 28,256,839 | 17,944,526 | 0 |
| 14 | 1,216,189 | 43,795,028 | 27,152,026 | 0 |
| 15 | 3,747,165 | 28,391,169 | 16,777,895 | 0 |
| 16 | 5,805,056 | 8,112,688 | 4,060,287 | 0 |
| 17 | 3,785,189 | 1,097,634 | 273,034 | 0 |
| 18 | 1,145,348 | 45,088 | 1,051 | 0 |
| 19 | 200,487 | 78 | 0 | 0 |
| 20 | 5,678 | 0 | 0 | 0 |
