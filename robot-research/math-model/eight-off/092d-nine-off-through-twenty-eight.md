# Nine of twelve bases avoid every frame through order 28

**Theorem, computer-assisted.** Suppose a family of N ≤ 28
distinct real rays in three dimensions is uncolourable with
exactly twelve geometric bases. Impose every perpendicular pair.
Then at least nine bases avoid any orthogonal frame, even when
some axes are absent. This complements
[087d](../path-frames/087d-nine-bases-off-any-frame.md) at 29.

For counting components we can assume every ray belongs to a
basis. Indeed an uncovered ray can be restored at zero. Deleting
all such rays preserves the geometric bases and uncolourability.

## 1. The only possible exception

The covered family is ray-critical, since deleting a ray loses a
basis and [056x](../base-types/056x-twelve-through-thirty.md)
requires twelve. Each ray occurs once or twice by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
Call twice-used rays ordinary and the others private.

A frame with at most one axis present meets at most two bases.
With two axes present these form an extra pair, so apply
[092c](092c-extra-pairs-through-twenty-nine.md). A present frame
meets the sum of its multiplicities minus two bases. To meet
four requires **three ordinary rays**.

Take this last basis for the axes. There are exactly eight bases
off the axes. Nine rays are already accounted for, the axes and
the two further mates of each axis. These are all distinct, and
none are among the at least fifteen interiors of
[047f](../interior/047f-fourteen-interiors.md). Thus N ≥ 24.

## 2. Exhaustion

Use [092 §§2–4](092-nine-off-a-frame-at-fifteen.md) with a present
frame and one old pair per axis. Use both extra tests of 092c §2.
Each ray has multiplicity at most two, and each old normal can
occur in at most one more basis. The eight-base code treats these
cases directly. The second-extra and degree tests apply at **every**
ordinary ray since each has ten bases away. No interval computation
was needed.

| Key | Words | Records | Nodes | Rows | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 22224 | 39 | 1,261,539 | 0 | 0 | 0 |
| 22225 | 132 | 5,358,598 | 87 | 69 | 0 |
| 22226 | 246 | 8,177,763 | 2,804,166 | 1,915,048 | 0 |
| 22227 | 334 | 6,233,748 | 134,529,613 | 92,692,908 | 0 |
| 22228 | 371 | 2,729,452 | 829,756,364 | 573,726,948 | 0 |

From this directory with Bash, Python 3 and a C++20 compiler,

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-222.XXXXXXXX")
python3 -B residual.py "$w" 12
for key in 222{24..28}
do
    python3 -B eight.py "$key" | "$w/eight" "$key" stream | "$w/run12"
done
~~~

## 3. What is left

For the covered family join two of the twelve bases when they
share a ray. This simple graph has 36−N edges, one per ordinary
ray. The theorem gives maximum degree two. Hence there are
**N−24 path components** including isolated vertices, with all
other components cycles of length at least five. A triangle would
force the three distinct joining rays to form one basis and a
four-cycle would force two distinct common perpendiculars.

For every edge the number of other edges incident to either
endpoint is at least 28−N by
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md).
It is at most two. Thus N ≥ 26. At N = 26 only a ten-cycle
or two five-cycles with two isolated vertices are possible.
At N = 27 there is no path on exactly two vertices. At all
these orders **any matching** selects independent rays by
092c, so in particular a perfect matching is impossible.
