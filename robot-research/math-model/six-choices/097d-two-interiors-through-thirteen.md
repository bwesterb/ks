# Six choices through thirteen bases need two interiors

**Theorem, computer-assisted.** Suppose a family of at most
thirty real rays in dimension three is uncolourable with all
perpendicularities and all T geometric bases imposed. Let six
independent rays S meet every basis except F.

* If T ≤ 13, **at least two members of S are interior** in F.
* If T = 14 and all six are shared, the same holds. Shared
  means occurring in at least two bases.

Thus the possible numbers of blockers at the three axes of
F reduce to 2,1,1 and 1,1,1 in these cases. There must be a
blocker at each axis to prevent adding that axis. We
can pass to a ray-critical subset, which
retains F by uncolourability and all six members of S by
[064zzh](../island-skeleton/064zzh-six-for-one-miss.md).
The number of bases can only go down. If fourteen remain,
all the original bases and hence all six multiplicities are
unchanged. Otherwise we use the first claim.

In the resulting critical family every ray occurs in a basis.
We have T ≥ 12 by
[056x](../base-types/056x-twelve-through-thirty.md).
The case of six blockers is already excluded by
[097b](097b-six-blockers-through-thirty.md). We assume here
there are **five blockers and one interior D**.

## 1. Sides and triples

Use F as frame with signs chosen to put D in octant 0, the
positive octant. Write i for the octant in which just coordinate
i has the opposite sign, up to simultaneous reversal. A
non-axis ray in the plane perpendicular to axis i is a normal
of label i. Its sign is that of the product of its two nonzero
coordinates.

A basis other than F meeting an axis consists of that axis,
a blocker in its plane and the blocker’s opposite-sign mate
there. Call this an old pair. Such a pair accounts for at most
one basis per blocker. Every basis disjoint from F is either
a **side** with a normal of label i and two interiors, or
entirely interior. A side can have either sign for its normal.
Its interior octants are the edge 0i if negative and the
complementary edge if positive, as in 097b §2.

* Each blocker participates in sides of just its own edge.
  There must be a **positive blocker with a side at every
  label i**. Otherwise choose the closed positive octant with
  nonzero coordinate i, by
  [064p §1](../island-skeleton/064p-blockers-by-octants.md).
  This meets each basis through D, each axis basis and all
  sides through blockers.
* Any side through D at label i has octants 0i and the
  unique normal perpendicular to D and axis i. There is
  at most one such side per label. Its normal is either
  the mate of a positive blocker in an old pair or a new
  normal. If D occurs only once, a new normal is impossible.
  Indeed that normal is compatible with every blocker, since
  otherwise it would be in an old pair with one. Replacing
  D by the new normal would therefore contradict 097b.
* A basis through D entirely in the interior has three
  distinct octants, omitting one nonzero octant. If a
  label i has neither a negative blocker nor a D-side, each
  of the two nonzero octants other than i must be omitted
  at least once. For either such octant the closed-octant
  choice with coordinate i nonzero already meets F, all old
  pairs and all sides, by 064p.

The multiplicities r of the six centres sum to T−1 and each
lies between one and T−10 by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
At fourteen use lower limit two for these six. For each label
i the number of old pairs is at most T−11 by the same upper
limit on the axis.

[one_interior.py](one_interior.py) lists the five blocker edges
and the decorations on each, namely an old pair flag, whether
its old mate occurs at D, and the multiplicity. For D keep
its side labels and the omitted octants of its other bases.
Under permutations of the three axes fixing octant 0 minimise
the sorted list of **edges alone** first. Then minimise the
decorated list and the two lists for D under permutations
preserving the first minimum. Repeated entries are allowed.
The transformations used in §2 permute identical blockers
and identical rows within a star, together with the remaining
axis permutations.

## 2. Interior identifications

Use [one_frames.cpp](one_frames.cpp). Number the R rows
disjoint from F first, then the old pairs and F itself.
All six centres and all normals have already been assigned.
A side through D has one further interior slot, each other
row disjoint from F has two. Any repeated interior other
than D identifies a block of at most T−10 slots of a common
octant in different rows. Two sides in one plane cannot
share a slot since its normal there is unique.

Use the same block enumeration and prefix test as
[092 §3](../eight-off/092-nine-off-a-frame-at-fifteen.md).
Initially join bases that share an assigned ray. Before
joining all rows of a block they must be pairwise at
distance at least four. A shorter path would repeat a
basis pair, force two bases equal or create a square.
Insert blocks in increasing order and keep a prefix if
its sorted list is least among all its sorted images.
Unused slots receive distinct interiors.

Write n for the number of interiors including D, q for
the total old pairs and f for new normals at D. The order
is N = n+8+q+f. Use 26 ≤ N ≤ 30 and n ≥ 15 as in 097b.
In particular n ≤ 22. Require at least six untouched bases
at every axis, i.e. R minus the sides of that label is at
least six, by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).

## 3. Necessary contacts

Add all basis pairs and all perpendicularities at axes.
Use the initial degree and incidence tests of 097b §§3–4
including its reservations for additional neighbours. Also
use the degree bound N−21 at r = T−10 from
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md).

At any axis with a sole blocker C, some side through C needs
both interior slots perpendicular to other members of S, as
in 064zzh §1. Indeed, otherwise replace C by its axis and
fill each remaining side at C with an unblocked interior.
All these new choices are compatible across the different
pairs in the same plane. For this test count a slot as
possibly blocked if it is already adjacent to a suitable
centre or could be joined to it. Require compatible octants
or normal sign, no new triangle or square, and enough room
in the k counts of 097b §4 at both ends. Joining to y costs
r(y) there, less one if discharging a reserved neighbour.

For T = 12 use the 092 contact solver unchanged. For T = 13
and T = 14 use the two-selection test of
[092c](../eight-off/092c-extra-pairs-through-twenty-nine.md),
with its private-ray test at thirteen. Apply also its extra-pair
bound r(x)+r(y) ≤ T−9 when N ≤ 29 or T = 14, and degree
bounds N−20 in general and N−21 at multiplicity T−10. In
these two runs disallow extra pairs between D and blockers.
The [driver](one_build.py) constructs these variants. No
terminal graphs reach the interval test.

## 4. Replay

In this directory with Bash, Python 3 and a C++20 compiler,
with assertions enabled,

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/six.XXXXXXXX")
python3 -B one_build.py "$w" 12 13 14
for t in 12 13 14
do
    python3 -B one_interior.py "$t" | "$w/frames$t" stream | "$w/run$t"
done
~~~

Forms count the inputs of §1. Records count graphs sent to
the contact solver. Rows are branching nodes in its search.

| T | Forms | Records | Nodes | Rows | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 12 | 513 | 154,778 | 16,307,577 | 10,645,226 | 0 |
| 13 | 29,588 | 22,258,240 | 195,600,862 | 126,840,072 | 0 |
| 14 | 2,780 | 17,701,491 | 104,499,459 | 63,142,429 | 0 |

The runs were split by input form and summed. The public
generator was checked against the combined input lists,
allowing reordering at fourteen.
