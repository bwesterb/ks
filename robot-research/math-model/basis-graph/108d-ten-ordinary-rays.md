# Enumerating the ten ordinary rays first

Use all thirteen geometric bases on 29 distinct real rays in
dimension three. Assume flatness, so ten rays occur twice
(ordinary) and nineteen once (private). Suppose the system
is uncolourable. Take the 78 incidence shapes left by
[094e](../loose-thirteen/094e-two-pendant-neighbours.md).
Before adding any extra pair involving a private ray, draw the
graph on the ten ordinary rays, marking its basis pairs.

**Result, computer-assisted.** Apply the explicit tests below.
For the 29 shapes without a full basis, the 9,091 different
marked graphs have just **nine** geometric failures. For the
49 shapes with a full basis all 3,885 pass. Every pass has
a faithful integer placement **on all 29 rays** retaining
exactly the basis pairs and the chosen extra pairs. Every
one of those graphs admits a proper three-colouring.

Thus the unmarked graph gives a small catalogue, but the
marking and the private-ray contacts still carry substantial
information. The faithful examples have exactly the selected
contacts. Extra contacts needed for uncolourability would
require another placement.

## 1. What to mark

Join ordinary rays sharing a basis, making the mate graph.
This is the line graph of the graph H of bases. Its triangles
come exactly from full bases. Indeed three edges pairwise
meeting without a common endpoint would form a triangle in H,
impossible by [108](108-what-the-graph-of-bases-determines.md).
Mark these mate edges when adding extra perpendicular pairs.

The marked graph determines the incidence shape. Recover one
basis per mate triangle and one per mate edge outside triangles.
At each ordinary ray make up the count to two with bases using
no other ordinary ray. Add the remaining isolated bases to
reach thirteen and fill every free slot with its own private
ray. In particular every automorphism of the mate graph lifts
to the original incidences. This also handles a twice-used
ray with no ordinary mate.

## 2. Which graphs to try

At x let z(x) be its mate degree on the ten vertices and d(x)
its number of added neighbours there. Use just these tests.

* Introduce no triangle or square in adding the extra pairs.
* On an added pair xy require z(x),z(y) ≤ 2 and
  z(x)+z(y) ≤ 3 by [094f](../loose-thirteen/094f-shared-mates-at-an-extra-pair.md).
* Meet every independent six of the mate graph with an added
  edge by [097h](../six-choices/097h-five-at-twenty-nine.md).
* Put L(x) = z(x)+2d(x). Increase to at least two, and to at
  least three if z(x)=0 and d(x)=1. Require L(x) ≤ 5 at each
  vertex and L(x)+L(y) ≤ 9 on added pairs.

For the last test L bounds from below k, the number of bases
missing x but containing one of its perpendicular neighbours.
With just one ordinary mate at least one extra neighbour is
needed by [046f](../winner-backup/046f-both-mates-and-high-rays.md).
With none at least two are needed. Indeed delete x and its four
private mates. Any sole extra neighbour can be given zero on
the remaining 24 rays by [093](../forced-one/093-two-wings-at-twenty-four.md),
so we could restore x at one. Use
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
for k ≤ 5 and 094f §1 for the sum bound, since the four old
bases and at most five sides contribute to k(x)+k(y).

## 3. Counts and checks

Enumerate subsets of the extra pairs in increasing edge order.
Use the automorphisms of the mate graph to identify choices.
Within each row below, also forget all markings and identify
the plain ten-vertex graphs by isomorphism. The labelled column
counts each extra subset once for each original shape in its
given labelling.

| Full basis | Shapes | Labelled | Marked | Plain | Placed marked |
|:---|---:|---:|---:|---:|---:|
| Absent | 29 | 84,617 | 9,091 | 203 | 9,082 |
| Present | 49 | 25,438 | 3,885 | 470 | 3,885 |

| Full basis | 0 added | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| Absent | 15 | 85 | 568 | 2,060 | 3,713 | 2,310 | 336 | 4 |
| Present | 45 | 211 | 756 | 1,351 | 1,173 | 334 | 15 | 0 |

All nine failures have the Petersen graph minus one edge
as their unmarked graph. By [105 §3](../local-freedom/105-eleven-rays-and-two-angles.md)
the last edge is forced. They are impossible as **exact**
graphs on the ten vertices. The numbers are 2, 3, 3 and 1
on lines 150, 311, 312 and 314 respectively of
[flat13](../flat-data/flat13.txt).

For every other marked graph, restore all basis pairs and
peel vertices of degree at most two. Only one case has a
nonempty 3-core, on line 405. Use the integer start numbered
8 in [108b](108b-the-first-forced-field.md). Apply the
insertion procedure of 108, checking distinctness and every
dot product exactly. Each inserted vertex also contributes
independent equation rows, so the right-angle equations at
the witness have full row rank. For three-colouring it suffices
to check the ordinary graph. Complete each basis using its
private slots.

Run `python3 -B ordinary_cores.py` here with assertions enabled.
The [checker](ordinary_cores.py) includes the orbit counts,
three-colourings, and integer placement checks.
