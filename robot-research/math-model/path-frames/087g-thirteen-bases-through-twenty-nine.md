# Thirteen geometric bases through order 29

**Theorem, computer-assisted.** Every uncolourable family of at
most 29 distinct real rays in dimension three contains **at least
thirteen geometric bases**. Require one ray per basis and forbid
every perpendicular pair. Coverage and criticality are unnecessary.
This proof does not assume a lower bound from a search by order.

In particular, any uncolourable family on thirty rays with
exactly twelve geometric bases covers **every ray**. The matching
bound of [087h](087h-four-ordinary-choices.md) therefore applies
to it without a separate coverage hypothesis.

## 1. Choosing a frame

A ray in no basis can be deleted since one can always restore
it at zero. Write N for the number of covered rays. Use
[056x](../base-types/056x-twelve-through-thirty.md) to require
twelve bases, and [087f](087f-thirteen-bases-on-twenty-nine.md)
when N = 29. Suppose there are twelve and N ≤ 28.

Use [092d §3](../eight-off/092d-nine-off-through-twenty-eight.md).
Every ray occurs once or twice. Call these rays private and
ordinary respectively. Joining bases meeting at an ordinary
ray gives cycles of length at least five and exactly N−24
path components, allowing isolated vertices as paths. We have
26 ≤ N ≤ 28. Endpoints of every edge have degree sum at least
30−N. Two ordinary rays can be perpendicular only in a common
basis by [092c](../eight-off/092c-extra-pairs-through-twenty-nine.md).

Take F on a longest cycle if there is any cycle. Otherwise
take F at the middle of a longest path. Such a path has at
least three vertices since there are twelve vertices and just
two to four paths. Write x,y,z for the rays of F, sharing
x and y with adjacent bases U,V. There are nine bases
disjoint from F.

Use the three word lists of [087e §1](087e-two-remaining-paths.md).
Each of the planes of x and y has an old pair of normals from
U or V. The keys are indices of earlier inputs with the indicated
uses of old normals. They are independent of the current order N.

| Root component | Uses at x,y outside U,V | Key |
|---|---|---:|
| Cycle or path on at least five vertices | 1,1 | 33 |
| Path on four vertices | 1,0 | 41 |
| Path on three vertices | 0,0 | 49 |

As in 087e, there are one to three sides for each axis.
Indeed every axis has nine bases disjoint from F to test,
of which at least six must be untouched by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
At z criticality requires an extra neighbour. For x or y
with terminal neighbour an extra neighbour is needed by
[046f §1](../winner-backup/046f-both-mates-and-high-rays.md)
since there is just one ordinary mate. In the other cases
the old normal supplies a side.

## 2. Completion and counts

Use [087c §2](087c-cycles-at-twenty-nine.md) with exactly
36−N ordinary rays, including the two axes and the ordinary
plane normals. A free normal of x or y must be private. Keep
the same tests on signed words, unpaired groups, permutations
and occupied slots. Impose the component test of §1 and
require at least fifteen interiors by
[047f](../interior/047f-fourteen-interiors.md).

Use the initial degree and neighbour tests and the search for
additional perpendicularities in 092c, with ordinary-to-ordinary
extra pairs forbidden. An ordinary ray with no ordinary mates
needs at least two extra neighbours. This follows as in
[066k §1](../flat-cycles/066k-no-ordinary-extra-through-thirty.md)
by taking that ray at one and prescribing its single possible
extra neighbour at zero on at most N−5 covered rays in ten
bases. The sum of degrees in a basis is at most N−12 by 047f.
There is no matching-of-five test in this calculation.

| N | Key | Records | Search nodes | Branch rows | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 26 | 33 | 166,005 | 511,204 | 359,960 | 0 |
| 26 | 41,49 | 0 | 0 | 0 | 0 |
| 27 | 33 | 3,802,511 | 48,337,344 | 33,514,810 | 0 |
| 27 | 41 | 767,186 | 225,592 | 0 | 0 |
| 27 | 49 | 0 | 0 | 0 | 0 |
| 28 | 33 | 3,414,899 | 782,255,098 | 539,533,228 | 0 |
| 28 | 41 | 3,401,388 | 81,819,685 | 56,445,551 | 0 |
| 28 | 49 | 461,522 | 8,172,933 | 5,523,415 | 0 |
| Total | | 12,013,511 | 921,321,856 | 635,376,964 | 0 |

No record needed an interval test. This excludes every remaining
case. It is a bound for **all geometric bases present**. A
sublist of required bases may have different cardinality.

## 3. Replay

Use Bash, Python 3, assertions and a C++20 compiler from this
folder. [other_orders.py](other_orders.py) without the optional
flag of 087h gives the sources and word lists used above. The
filter prints separate counts for the component patterns.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
work=$(mktemp -d "$TMPDIR/paths.XXXXXXXX")
python3 -B other_orders.py "$work"
cd "$work"
for n in 26 27 28
do
    for p in 49 41 33
    do
        ./filter "$p" "$n" '*' <"w$p" | ./run12
    done
done
~~~

Both generated C++ sources, the log-order header and all three
word lists were compared byte by byte with the run inputs.
