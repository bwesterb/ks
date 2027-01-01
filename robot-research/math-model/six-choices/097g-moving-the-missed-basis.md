# Moving the missed basis along a path

Use at most thirty distinct real rays in dimension three with
all perpendicularities and all thirteen geometric bases imposed.
Assume each ray occurs in one or two bases, called private and
ordinary respectively. Join bases at ordinary rays to form H.
Each edge of H corresponds to one ray. Call a basis full when
all three rays are ordinary.

**Theorem, computer-assisted.** Suppose the system is uncolourable
and S consists of six independent rays meeting all bases except F.
**Each axis of F is perpendicular to exactly one member of S.**
In particular S consists of six ordinary rays and gives a matching
covering all but one vertex of H.

**Further conclusion at order 29.** If there is a full basis,
such an S is impossible. Hence in that case any independent set
contains at most five ordinary rays.

## 1. Sliding along a path

The first conclusion gives a rule with no path length parameter.
Start at the uncovered basis F, take any edge x to G, then the
matched edge y from G to D. These are rays and x is perpendicular
to y. This accounts for the unique blocker of x in S. Therefore

    S' = (S ∖ {y}) ∪ {x}

is again independent, with D now the only missed basis. The
hypotheses apply again. **Every sequence of such moves keeps the
selected rays independent**, even if the choices off this path
never change. At any reached vacancy, every private ray there
has exactly one perpendicularity to the current choices.

For instance, on a component which is a path of odd order and
contains the vacancy, every other vertex starting at the first
can be made vacant, and every edge occurs in some such matching.
On an odd cycle every vertex can be made vacant. It follows that
every ordinary ray in the component is compatible with every
selected ray outside the component. This only uses a starting
independent matching. It need not follow from a matching of the
abstract graph alone.

## 2. Reducing the checks

Deleting a ray loses at least one basis. Thus
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md)
gives ray-criticality, and the order N is at least 26 by
[048f](../frame-budget/048f-twenty-five-rays.md). To meet twelve
bases each member of S occurs twice. Each axis of F has at
least one blocker, since otherwise we can add it. At least
two of S are interior to F by
[097d](097d-two-interiors-through-thirteen.md).
Writing h for the number of such interiors gives only

    h = 2    blocker counts 2,1,1
    h = 3    blocker counts 1,1,1.

To prove the first conclusion it suffices to exclude h = 2.

For the further conclusion suppose N = 29 and there is a full
basis. By [094e](../loose-thirteen/094e-two-pendant-neighbours.md)
every full basis has at least two pendant neighbours. At most
one of them can be matched, so there is **just one** full basis
and it has exactly two pendant neighbours. One of them is F.
The third neighbour has degree two.

In fact only four of the 49 shapes with a full basis in 094e
admit a matching of six. In the reduced diagram obtained by
removing both pendants, the path with the former full basis
has odd order at least three. All other components have even
order. An even cycle would need at least six vertices on top
of 3+2+2 on the three paths, exceeding the eleven available.
The path orders, with the marked path first, are

    (7,2,2),   (5,2,4),   (3,2,6),   (3,4,4).

The h = 3 check uses just the local requirements on the full
basis and F. It does not need this list of four shapes.

## 3. Generating the cases

Use [near.py](near.py) with [097e §§2–3](097e-three-single-blockers.md).
The six centres have multiplicity two, as does each other
repeated ray. At each axis there is at most one old pair,
meaning the two other rays of a basis through the axis.
Let q count old pairs in all. Each of the 12−q remaining
bases is a side or an interior triple of the frame at F.
A side uses a normal of one label and two interiors. At
most 6−q sides of any one label are allowed, since at least
six bases avoid the corresponding plane by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).

Let d count sides through selected interiors, f count distinct
new normals on those sides and p₀ count double interior slots
apart from the centres. The twelve bases hit by S now contribute
twenty-four non-centre slots, giving

    N = 33 − q − (d−f) − p₀.

As in 097e, identify pairs only in equal octants. For N = 29
split the search in two. In the case without a full basis
exclude q = 3 and repetitions of an old mate, since that
would make the old basis full. Also disallow a third incident
edge at any vertex of H. In the complementary case require
a full basis after all identifications. For h = 3 and a full
basis impose the pendant conditions of §2 at this point.

Use [097d §3](097d-two-interiors-through-thirteen.md) at every
label with a unique blocker, and the same contact search as
097e at T = 13. Extra perpendicularities between ordinary
rays are allowed unless both are selected. No interval check
was reached. The numeric target 29 in the program means
*with* a full basis. The target `simple` means order 29
without a full basis.

## 4. Replay

From this directory with Bash and a C++20 compiler,

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/slide.XXXXXXXX")
python3 -B near.py build "$w" simple 26 27 28 29 30 pendant
python3 -B near.py 2 simple > "$w/light"
python3 -B near.py 2 all > "$w/two"
python3 -B near.py 3 all > "$w/three"
"$w/simple" stream < "$w/light" | "$w/run13"
for n in 26 27 28 29 30
do
    "$w/$n" stream < "$w/two" | "$w/run13"
done
"$w/pendant" stream < "$w/three" | "$w/run13"
~~~

The three files have 2,597, 5,019 and 77,712 forms respectively
after assigning the normal identifications. Rows count branching
nodes.

| h | Order and restriction | Records | Nodes | Rows | Unresolved |
|---:|:---|---:|---:|---:|---:|
| 2 | 26 | 11,506,406 | 11,981,997 | 4,041,394 | 0 |
| 2 | 27 | 9,876,173 | 27,918,306 | 15,636,590 | 0 |
| 2 | 28 | 5,066,362 | 51,571,256 | 33,092,346 | 0 |
| 2 | 29 without full | 561,304 | 39,804,328 | 26,081,880 | 0 |
| 2 | 29 with full | 1,121,174 | 45,049,217 | 29,884,324 | 0 |
| 2 | 30 | 376,102 | 126,841,333 | 84,205,193 | 0 |
| 3 | 29 with full | 278,144 | 17,399,373 | 11,645,088 | 0 |

This leaves open the existence of six independent ordinary
choices **without** a full basis at order 29.
