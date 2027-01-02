# Flat families through 27 rays

**Theorem, computer-assisted.** Every family of at most 27
distinct real rays in dimension three in which no ray belongs
to more than two geometric bases admits a colouring, imposing
all perpendicularities and all geometric bases.

This rechecks the flat part at order 27 without the earlier
search by order or its obstruction library. It reuses its
extra-pair solver as in [048g](048g-twenty-six-rays.md).
It does not improve the overall lower bound.

## 1. Graphs and extra neighbours

Pass to an inclusion-minimal uncolourable family. By 048g
it would have 27 rays. Every ray belongs to a basis, since
a ray in none could be restored at zero. Call rays private
or ordinary according as they belong to one or two bases.

There are 13 ≤ T ≤ 18 bases by
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md)
and counting slots. By 048g §1 the ordinary rays are exactly
the 3T−27 edges of a simple graph H on the bases of maximum
degree three and girth at least five. Fill remaining slots
with distinct private rays. This specifies all bases.

Write z for the number of ordinary mates of a ray across
its incident bases. Beyond the pairs inside the bases,

* an ordinary ray with z = 1 needs an extra neighbour by
  [046f §1](../winner-backup/046f-both-mates-and-high-rays.md),
* every ray with z = 0 needs **two** extra neighbours.

For the second assertion delete the ray and all its mates.
This removes three or five rays, the mates all private. If
there is just one extra neighbour, assign it zero by
[093](../forced-one/093-two-wings-at-twenty-four.md).
With none, take any colouring of the remainder. Restore the
deleted ray at one and its mates at zero, a contradiction.
For private rays the test at order 26 applied also to z = 1.
Here deleting two private slots would leave 25, so we drop it.

## 2. Completion and replay

Use the solver and interval test of 048g §2 with the preceding
clauses. The bound of six untouched bases and the four-octant
test there apply also at 27. No new triangles or four-cycles
are allowed. A skipped supergraph of a candidate excluded by
the interval test would still contain the refuting edges.

| T | Graphs H | Solver conflicts | Candidates checked by intervals | Unresolved |
|---:|---:|---:|---:|---:|
| 13 | 1,346 | 562,986,835 | 0 | 0 |
| 14 | 7,551 | 277,194,490 | 16 | 0 |
| 15 | 26,294 | 68,912,694 | 5,632 | 0 |
| 16 | 40,397 | 8,443,261 | 8,374 | 0 |
| 17 | 16,138 | 1,298,443 | 14,153 | 0 |
| 18 | 455 | 3,951 | 3 | 0 |
| All | 92,181 | 918,839,674 | 28,178 | 0 |

Use [degree26.py](degree26.py) in this directory with
the same prerequisites and PREFIX as 048g. Omit the option
for the original order-26 check.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/degree27.XXXXXXXX")
python3 -B degree26.py "$w" "$PREFIX" geng --order 27
~~~

There were 270 batches at T = 13 and 609 at higher T.
After the calculation we regenerated the six graph lists and
the input structures, checked the generated solver source
against the replay, checked batch coverage and reran the
interval test on the concatenated candidates. Branch counts
may depend on graph order and solver versions.
