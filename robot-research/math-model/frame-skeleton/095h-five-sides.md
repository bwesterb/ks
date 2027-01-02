# At most five sides among fifteen interiors force the rigid cubic 39

Choose any orthonormal frame in real dimension three, even with
axes absent. An interior ray is a ray off all three coordinate
planes. A side is a pair of perpendicular interiors whose span
contains an axis. The side counts even when its normal is absent.

**Theorem, computer-assisted.** Among ray-critical KS systems
with exactly fifteen interiors and at most five sides, there is
just one up to permutations and reflections of the frame. It has
**39 rays, three sides and three interior bases** and is the
rigid system over ℚ(∛2) of
[056c](../base-types/056c-a-rigid-cubic-example.md).

Consequently, in **any uncolourable family through 30 rays**,
every frame with exactly fifteen interiors has **six to eight
sides**, hence seven to nine components of its side forest.
There are at least two interior bases. For the upper bound use
[095g](095g-nine-sides.md), and for the bases use
[095e](095e-fifteen-interiors-need-a-basis.md) and
[095f](095f-one-interior-basis.md). In passing to a critical
subset all fifteen interiors remain by
[047f](../interior/047f-fourteen-interiors.md), and the side
count depends only on these fifteen and the frame.

In particular, at a basis x,y,z of a family of order N ≤ 30
where d(x)+d(y)+d(z) = N−12, there are at least **twelve
perpendicular pairs entirely among the interiors**. Six are
sides and another six come from two bases. If m bases avoid
the axes and g of these are interior bases, at least
max(0,6+g−m) sides are extra pairs. Indeed the remaining m−g
bases use one side each.

## 1. Exhaustion

Work with a ray-critical family, with no bound on its order.
Form G on the fifteen interiors using all sides and all three
edges of each interior basis. No other perpendicular pairs are
required at this stage. Every interior occurs in a basis by
criticality, so G has no isolate. Complete the planes as in
[095b](095b-fifteen-interiors-need-four-trees.md). Use its root
test and the same necessary relations, signed orders and interval
test as [095d](095d-five-trees-and-fifteen-interiors.md).

| Sides | Graphs | Octant assignments | Orders | Leaves | After logs | After intervals |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 78 | 1,557,542 | 38,236 | 496 | 0 | 0 |
| 1 | 524 | 9,987,617 | 639,324 | 3,017 | 0 | 0 |
| 2 | 3,876 | 60,999,008 | 4,428,834 | 47,047 | 34 | 0 |
| 3 | 17,815 | 226,455,646 | 20,387,566 | 383,404 | 2,257 | 2 |
| 4 | 71,319 | 720,205,558 | 61,426,916 | 1,893,211 | 6,514 | 0 |
| 5 | 223,044 | 1,784,676,779 | 155,593,331 | 6,118,071 | 33,190 | 0 |

All these graphs pass the root test. The two remaining rows have
the same interior graph. It consists of the three isolated edges
01, 23, 45 and the three triangles on 678, 9 10 11, 12 13 14,
using labels 0 through 14. The octants are

    010212013023123.

The three side labels are 1,2,3 in order. The three interior
triples have common octant 3. Translate the octants by bitwise
exclusive-or with 3, an axis reflection, to put that octant at
zero. Both resulting plane graphs, including the forced contacts
from the logarithmic relations, are exactly the graph of 056c,
by the relabelling test of
[056d §3](../base-types/056d-essential-basis-at-six.md).

## 2. Why a subfamily or different completion cannot intervene

The rigidity argument of 056c applies to these formal plane
normals even before we know which ones were originally present,
as in 056d §3. It fixes the fifteen interior directions. There
are no further interior bases or sides.

Use 056d §4. Any colouring of the cubic 39 respecting the
original positive requirements on it extends to the rest of the
planes. In each plane the only extra possible contact with an
interior has a perpendicular mate with no interior neighbour.
Extra mates of the unpaired plane rays can be filled
complementarily when the axis is off. Thus even when the frame
was initially allowed to be absent, every one of the sixteen
indispensable positive requirements of 056c must have been
present. These cover the whole 39. Criticality gives equality.
Conversely 056c has exactly the three stated sides, as seen
from its plane contacts and the list of interior edges.

## Replay

Run [side_order.py](side_order.py) with assertions enabled,
Python 3 and a C++20 compiler supporting unsigned 128-bit
integers. The original calculation split each post-root file
into consecutive groups of at most 6,000 graphs. The post-root
lists were independently regenerated and compared byte for byte.

    TMPDIR="$HOME/tmp" python3 -B side_order.py --sides 0 1 2 3 4 5

The last step calls the identification function in
[essential.py](../base-types/essential.py) on both survivors.
