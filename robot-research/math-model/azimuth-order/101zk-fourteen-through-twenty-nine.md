# Fourteen bases at an external pole through order 29

**Theorem, computer-assisted.** Let at most 29 distinct real
rays in dimension three form a ray-critical KS family. Use
all geometric bases and pairs. At T ≥ 14 bases, **each external
direction X has at least seven untouched bases**, meaning bases
with no ray perpendicular to X. Thus a plane whose normal is
absent meets at most T−7 bases.

At T ≥ 15 this holds through order 30 by
[101zj](101zj-fifteen-at-an-external-pole.md). This note uses
the same sweep at T = 14. We can now have an entire pair of
horizontal labels with no anchors on either. Its position in
the order must be included even though its crossing makes
no change to the six missing quadrants.

## 1. The group count

By [057zh](057zh-six-untouched-through-thirty.md), consider
exactly six untouched bases, called R. All other eight bases
are sides, each on one horizontal label and two active rays.
As in [101zi](101zi-seven-at-an-external-pole.md), an anchor
is a ray in R, repeated when in two R bases. Each group consists
of the active neighbours of a label or pair of perpendicular
labels. Remaining anchors are in individual groups. Count
occurrences of anchors in R with repetitions. Each group
contains at most two occurrences.

Write p for the number of repeated anchors, e for the number of
distinct extra anchors (neighbours at a label outside its sides).
Here p ≥ 1 and 27 ≤ N ≤ 29 by 101zi. Let d count occurrences
in groups of weight one and in groups with one occurrence at
each of two labels. Then d ≥ 4. For a group i with labels put

* hᵢ equal to its number of labels,
* gᵢ equal to its number of occurrences,
* eᵢ and dᵢ equal to its contributions to e and d.

The nonnegative integer

    cᵢ = eᵢ + (2hᵢ−gᵢ−dᵢ)/2

satisfies Σ cᵢ = N−25−d/2 ≤ N−27 by 101zi §3, using that
every ray is in a basis. For each group also record Dᵢ, its
number of labels minus the number of distinct anchors among
its side options. There are sixteen distinct side options
and 18−p distinct anchors. Therefore

    N = 34 − p + Σ Dᵢ.

All possibilities are in the table. The word option means a
singleton anchor in a side. An extra is also a singleton
unless specified otherwise. For an unpaired label without
extras the shared-mate requirement is exactly as in 101zj §1.
Thus it has two different singleton anchors as options and
at least two sides. There are at least three labels in total
and each carries at most four sides by
[057zk](../large-stars/057zk-two-large-stars.md).

| Type | Labels | Anchors | cᵢ | Dᵢ |
|:---|---:|:---|---:|---:|
| U | 1 | two options | 0 | −1 |
| P | 2 | one option per label | 0 | 0 |
| EXTRA | 1 | an extra | 1 | 1 |
| EXTRA_REPEAT | 1 | a repeated extra | 1 | 1 |
| EXTRA_MATE | 1 | an extra and an option | 1 | 0 |
| SINGLE | 2 | one option | 1 | 1 |
| REPEAT | 2 | a repeated anchor on a side | 1 | 1 |
| SAME | 2 | both options at one label | 1 | 0 |
| CROSS | 2 | an extra and an option at different labels | 1 | 1 |
| EXTRA_BOTH | 1 | two extras | 2 | 1 |
| EMPTY | 2 | none | 2 | 2 |
| SINGLE_EXTRA | 2 | an extra | 2 | 2 |
| REPEAT_EXTRA | 2 | a repeated extra | 2 | 2 |
| SAME_EXTRA | 2 | an extra and an option at one label | 2 | 1 |
| SAME_EXTRA_BOTH | 2 | both extras at one label | 3 | 2 |
| CROSS_BOTH | 2 | one extra per label | 2 | 2 |

The cost-three row is included for extensions to N = 30.

## 2. Incidences and schedules

Use [fourteen_frames.py](fourteen_frames.py). On the six
R bases take a simple graph with p edges, one per repeated
anchor. As in 101zi §4 it has maximum degree three, girth at
least five and p ≤ 6. Choose the multiset of positive-cost
rows with total at most N−27. The order equation then fixes
the number of U rows. Use zero to four P rows, since each
has at least two sides.

Follow [101zj §2](101zj-fifteen-at-an-external-pole.md#2-incidences)
for the anchor locations and the symmetry checks. For a repeated
anchor specify the edge of the graph, used only once. Order the
groups by table row, locations in R, numbers of sides, and the
bit for two options at one label being in the same side.
For a group with both an extra and an option, assign the extra
first. Sort the two locations when interchangeable, exchanging
side counts as well for P and CROSS_BOTH. With EMPTY sort the
two side counts. For the other paired groups place the occupied
or distinguished label first. Complete the incidence list and
impose all extra pairs at horizontal labels, forbidding every
other contact at these labels.

Use [fourteen_orders.hpp](fourteen_orders.hpp) to sweep the
six R bases as in 101zj §3, starting at a repeated anchor.
The first crossing moves two occurrences into the same empty
quadrant. The four remaining bases must initially miss one
quadrant each, giving the same 24 starting states. For an
EMPTY group, try its crossing at every possible position
with no change of state. Choose the first label's side-option
line in either of the two perpendicular positions, modulo a
half turn. The other label's line follows, and within each
side its two private options are interchangeable. Since
EMPTY costs two, there is at most one such group.

The contact solver and path signs are those of 101zj §4.
The multiplicity bound is now four. Use the extra pair bound
r(x)+r(y) ≤ T−9 from
[092c](../eight-off/092c-extra-pairs-through-twenty-nine.md).
At multiplicity four strengthen the degree bound to N−21 by
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md).
No schedule has an unresolved completion.

## 3. Replay

Use Bash, Python 3.10 or later and a C++20 compiler with
assertions enabled from this directory. The [build script](build_fourteen.py)
starts from the checker of 101zj.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/fourteen.XXXXXXXX")
python3 -B build_fourteen.py "$w"
for n in 27 28 29
do
    python3 -B fourteen_frames.py "$n" | "$w/fourteen_edges"
done
~~~

| N | Incidence lists | Schedules | Roots after signs | Search nodes | Branching nodes | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|
| 27 | 16,199 | 27,142 | 5,928 | 7,908 | 1,972 | 0 |
| 28 | 304,272 | 1,244,346 | 344,240 | 549,438 | 201,370 | 0 |
| 29 | 2,775,725 | 35,004,940 | 11,999,286 | 22,703,879 | 10,304,411 | 0 |

Schedules count completed orders at incidence lists passing
the initial degree and basis tests.
