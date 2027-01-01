# Fourteen bases at an external pole through order thirty

**Theorem, computer-assisted.** In a ray-critical KS family
of N ≤ 30 distinct real rays in
dimension three with T ≥ 14 geometric bases, **each plane
whose normal is absent meets at most T−7 bases**. Use all
geometric pairs and bases.

In such a plane every basis contributes at most one ray.
Thus the bound is also T−7 on the sum of basis multiplicities.
At T = 14 a plane through two rays used at least three times
each and a third used at least twice must have its normal in
the family. The same holds for any four coplanar rays each
used at least twice.

By [101zj](101zj-fifteen-at-an-external-pole.md) and
[101zk](101zk-fourteen-through-twenty-nine.md), only T = 14
and N = 30 remain. Fix an external direction X and call the
rays in X⊥ horizontal. By
[057zh](057zh-six-untouched-through-thirty.md) it suffices to
exclude exactly six bases untouched by that plane.

## 1. The group count and the disjoint case

Use the names and complete table of [101zk §1](101zk-fourteen-through-twenty-nine.md#1-the-group-count).
The six untouched bases R have eighteen slot occurrences.
Their rays are anchors. Every other basis is a side with a
horizontal label and two active options. There are sixteen
different options. Group the active neighbours of each label
together, merging the groups of two perpendicular labels.
Every anchor without a horizontal neighbour gets its own
group. Each group has at most two anchor occurrences by
[101zi](101zi-seven-at-an-external-pole.md).

Let p count anchors occurring twice in R. For p > 0 use all
groups in the table, with total cost at most N−27 = 3. In
particular include the group SAME_EXTRA_BOTH. Its two labels
are perpendicular. Two distinct anchors are extra neighbours
of one label, and the other label has no anchor neighbour.

For p = 0 there are eighteen different anchors. If h counts
labels and u counts anchors among the active options, then

    30 = 18 + 16 + h − u.

Thus u−h = 4. A group can contribute positively only at
one unpaired label with two distinct anchors among its
options, type U. Its contribution is one. It has at least
two sides since it has no extra neighbours and every ray
has degree at least three. As there are only eight sides,
the only possibility is **four U groups with two sides
apiece**. Within each group the two anchors may belong to
the same side or to separate sides.

## 2. The first crossing and reversal

Sweep the four quadrants of X⊥ as in [101zj §3](101zj-fifteen-at-an-external-pole.md#3-scheduling-the-crossings).
The state of each basis in R is its one missing quadrant.
Every quadrant must be missing at least once. At the crossing
of a group its occurrences move into the respective missing
quadrants. The corresponding states each increase by one
modulo four.

When p > 0 start with a repeated anchor as in 101zk.
For p = 0 start with any fixed U group. Its two anchors
project onto the same line. Name their missing quadrants
just before the crossing 0 and b. Here b is 0 for equal
directions and 2 for opposite directions. A repeated anchor
requires 0 and two anchors on the same side require 2.

The other four bases initially omit one quadrant each.
Indeed immediately before the crossing they must cover
every omission other than 0 and b, and immediately after
it they must cover 0 and b too.

**Reversal halves the initial states.** Reverse orientation
around X, taking the same first crossing. The state before
the new crossing comes from the state after the old one.
After rotation of the names the reflection acts by
q ↦ 1−q modulo four. This takes 1 and b+1 back to 0 and b.
The other four omissions all change parity. Hence take the
first of these four bases in index order to omit an even
quadrant, leaving twelve initial states for each b.
Interchangeable free anchors inside a basis can be renamed
in the new crossing order.

The rest of the sweep and the contact search are as in
101zk §2. In particular at T = 14 the extra-pair inequality
r(x)+r(y) ≤ T−9 holds through 30 rays by
[092c](../eight-off/092c-extra-pairs-through-twenty-nine.md).

## 3. Implementation and replay

[groups14.py](groups14.py) uses the group rows and relabellings
of [fourteen_frames.py](fourteen_frames.py). For each
intersection graph on R it supplies the possible multisets of
group types, all allowed rows of those types and their images
under the graph automorphisms. [groups14.hpp](groups14.hpp)
performs the same search for ordered representatives as
101zk. A prefix with a lexicographically smaller sorted image
can be discarded since sorting a full image can only decrease
its first entries relative to that sorted prefix.

The [build script](build_groups14.py) uses the 101zk contact
search. [fourteen_paths.hpp](fourteen_paths.hpp) tabulates
oriented areas by the positions in the sweep, as in 101zj §4.
With g groups a quarter turn is g steps. The positions
strictly within a quarter turn of i run from i−g+1 to i+g−1
modulo 4g. A sliding window gives the ray set for each such
interval. The two boundary positions are handled separately.

Use Bash, Python 3.10 or later and a C++20 compiler with
assertions enabled from this directory.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/groups14.XXXXXXXX")
python3 -B build_groups14.py "$w"
for p in 0 1 2 3 4 5 6
do
    python3 -B groups14.py 30 "$p" "$p" | "$w/groups14"
done
~~~

For a smaller replay append a zero-based graph index after
the second p. Incidence lists are counted after checking
the fixed pairs and common neighbours. Schedules count
completed orders on lists passing the initial degree and
basis tests. Roots count schedules passing the initial
sign test.

| p | Graphs | Incidence lists | Schedules | Roots | Search nodes | Branching nodes | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 121 | 15,211,768 | 15,036,464 | 142,629,430 | 107,089,360 | 0 |
| 1 | 1 | 27,906 | 37,640,006 | 27,736,191 | 91,130,141 | 60,123,110 | 0 |
| 2 | 2 | 684,756 | 70,116,150 | 36,367,796 | 69,780,541 | 32,261,866 | 0 |
| 3 | 4 | 3,589,265 | 81,150,426 | 27,522,062 | 36,301,688 | 8,630,644 | 0 |
| 4 | 5 | 6,348,893 | 56,135,598 | 12,049,877 | 13,210,042 | 1,143,333 | 0 |
| 5 | 5 | 3,895,656 | 20,728,999 | 2,404,396 | 2,458,060 | 52,396 | 0 |
| 6 | 2 | 556,058 | 2,858,717 | 252,981 | 254,391 | 1,367 | 0 |
| All | 20 | 15,102,655 | 283,841,664 | 121,369,767 | 355,764,293 | 209,302,076 | 0 |

No schedule has an unresolved completion. This excludes the
last case of six untouched bases.

As a cross-check, `python3 -B groups14.py 27 | "$w/groups14"` gives
16,199 incidence lists, 13,571 schedules, 2,964 roots,
3,954 nodes and 986 branching nodes. This agrees with
101zk on incidence lists and exactly halves all other
nonzero counts.
