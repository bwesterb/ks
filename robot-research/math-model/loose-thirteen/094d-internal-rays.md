# Internal paths and cycles have no extra perpendicularity

**Theorem, computer-assisted.** Use 29 distinct real rays in
dimension three with all perpendicularities and all thirteen
geometric bases. Suppose the family is uncolourable, every ray
occurs once or twice, and no basis consists entirely of twice-used
rays.

In the graph of bases, a twice-used ray is an edge. Call it
**internal** when both ends have degree two. This includes every
edge of a cycle. Two internal rays can be perpendicular **only
when they share a basis**. In particular any matching chosen
anywhere on the internal edges gives independent choices of rays.

This works simultaneously for the three paths and possible cycle
of [094c](094c-three-paths-and-a-cycle.md). The length of a path
does not enter the test. The totals 29 and 13 are used.

## 1. Four compulsory sides

By [087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md)
the system is ray-critical, since deleting a ray loses a basis.
At most two bases are isolated by
[094](094-two-loose-bases-at-thirteen.md).

Suppose internal rays x,y form an extra perpendicular pair. Their
common normal z is absent. Use x,y,z as the frame and write Hᵢ
for the plane normal to axis i. There are four bases through x
or y. Each has one further twice-used ray and one private ray.
Thus in each of H₁,H₂ there are two old pairs, each supplying
exactly **one** further occurrence. Their eight members are
distinct since the common normal is absent.

The nine bases disjoint from the frame are sides or interior
triples, as in [092 §2](../eight-off/092-nine-off-a-frame-at-fifteen.md).
A side uses one non-axis ray in a plane and two interiors, where
an interior has no zero coordinate. Denote the number of sides
using Hᵢ by sᵢ. Exactly 9−sᵢ bases miss Hᵢ, even for the absent
axis, so sᵢ ≤ 3 by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
All four octant words of the interior triples are needed since
z is absent, by the [frame lemma](../../notebook/23-sharper-rules.md).
Therefore

    s₁,s₂ ≥ 2,      s₁+s₂+s₃ ≤ 5.

Up to exchange of x,y the possibilities are **220, 221, 230**.
Every side beyond the four compulsory ones uses a single new
private normal. At h = 0 or 1 such normals there are 19−h
interiors occupying 23−h slots. Identify exactly four disjoint
pairs of interior slots.

## 2. Finite check

Use [inside.py](inside.py) with the generator and contact test
of [092c](../eight-off/092c-extra-pairs-through-twenty-nine.md).
On a side its two octants specify the sign of the normal.
We sort the two old signs at an axis, permuting the two old
pairs together with their unused members. Allow sign changes
of the frame and exchange of x,y when the side counts agree.
Allow permutations of identical rows. No two used members of
old pairs on a given plane come from the same pair. Thus no
pairing data beyond the signs and old or new flags need to be
preserved in these three cases.

Use nine rows in place of eight. Each slot identification has
size two. Keep bases of multiplicity sum at most five and at most
two loose bases. Use the two-selection check of 092c without
the additional private-ray test there. There is at most one
non-axis normal in H₃, so no additional edge there is possible.
No interval tests are reached.

| Sides | Words | Records | Nodes | Branch rows | Unresolved |
|:---|---:|---:|---:|---:|---:|
| 220 | 6 | 71,633 | 152,310,000 | 101,293,855 | 0 |
| 221 | 4 | 41,314 | 37,820,856 | 25,222,037 | 0 |
| 230 | 6 | 70,479 | 43,662,897 | 29,019,837 | 0 |

Use Bash, Python 3 and C++20 with assertions enabled in this
directory. The first two digits after the script name count
twice-used mates at x and y. The last three specify the sides.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-094d.XXXXXXXX")
python3 -B inside.py build "$w"
for s in 220 221 230
do
    python3 -B inside.py "22$s" | "$w/inside" 22029 stream | "$w/run13"
done
python3 -B path_counts.py
~~~

I checked the generated records for each row byte for byte
against the original special-purpose generator, and compared the
contact solver sources.

## 3. What the test buys

After excluding two edges at distance one, two or three in the
line graph, [path_counts.py](path_counts.py) gives the following
totals over the 29 diagrams without a full basis. A distance of
two or three would make a triangle or square of perpendicular
rays on adding the extra pair. Disconnected pairs are included.
There is no weighting by symmetry or search time.

| Twice-used mates at the two ends | Pairs still to consider before the theorem | Diagrams containing them |
|:---|---:|---:|
| 00 | 7 | 5 |
| 01 | 36 | 11 |
| 02 | 130 | 14 |
| 11 | 102 | 18 |
| 12 | 362 | 26 |
| 22 | 145 | 23 |

Thus **145 of 782** possible shared-to-shared extra pairs can
be forbidden at once. No whole incidence diagram is discarded
by this test alone.
