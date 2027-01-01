# At thirteen flat bases every one-miss choice has an interior

Take 29 distinct real rays in dimension three, imposing all
perpendicularities and all thirteen geometric bases. Assume
every ray occurs once or twice and the family is uncolourable.

**Theorem, computer-assisted.** Let S be any independent set
meeting all bases except F. **Some member of S has three nonzero
coordinates in F.** There is no bound on the size of S in the
hypothesis. This extends [107j](107j-seven-at-thirteen.md).

**Field consequence.** Whenever S generates, the squared cosines
within S determine the entire field by
[107n](107n-one-interior-gives-the-field.md). By
[107i](107i-two-generating-classes.md), the only possible
exception to generation is a missed basis F of three private
degree-three rays. In particular **any proper three-labelling
off two holes gives two disjoint classes each determining the
whole squared-cosine field**. Existence of such a labelling here
is given in 107i. The equalities concern the fields of the given
placement.

## 1. Matchings and the missed basis

The system is ray-critical by
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
Suppose all s choices are in the three coordinate planes of F.
They are called blockers. As in [097b §2](../six-choices/097b-six-blockers-through-thirty.md)
the remaining bases are

* old pairs consisting of one axis of F and a perpendicular pair
  in its plane, one of these two rays being a blocker, or
* sides with one blocker and two interior rays.

An unselected mate in an old pair is private, since a side
containing it would miss S. Every non-axis plane ray other than
a blocker is such a mate. For q old pairs the number of interior
rays is thus 26−s−q. It must be at least fifteen by
[047f](../interior/047f-fourteen-interiors.md), giving s ≤ 11−q.
There are at least six blockers by
[064p](../island-skeleton/064p-blockers-by-octants.md) and six
are impossible by 097b. We check sizes seven through eleven,
including an independent check of 107j.

Let H join bases sharing an ordinary ray, meaning one used
twice. Use the shapes of
[094e](../loose-thirteen/094e-two-pendant-neighbours.md). Without
a full basis keep just the fifteen shapes with three odd components
by [094g](../loose-thirteen/094g-no-extra-ordinary-pair.md).
Here a full basis consists of three ordinary rays.

Mark a vertex F. Its q neighbours are the bases with old pairs.
None is full by the private mate condition. The 12−s ordinary
choices form a matching of H away from F. It covers every full
basis other than F and includes every edge away from F incident
with a neighbour of F. Each remaining vertex away from F uses
a private choice. These matching edges and singletons index the
s distinct blockers. Each other edge of H away from F represents
an interior ray repeated at two sides.

The [driver](all_plane.py) enumerates these markings. To eliminate
isomorphic duplicates, label F and mark the matching edges. For
each connected component record the least rooted tree code over
all roots, sorting children and recording the marks. On a cycle
the code follows each branch to the first repeated vertex and
records the index of its earlier occurrence. This determines
the labelled cycle up to reversal. Sort the component codes.

## 2. Assigning octants

As in 107j, each blocker gives one edge in the complete graph
on four projective octants. There must be a side at all six
types of edge. The two sides of an ordinary blocker have the
same edge when it has two sides. Each old pair uses up one of
the three axis labels, determined by the edge at its blocker.
No label can be used twice for an old pair. Without a full
basis we also reject an ordinary blocker with no old pair in
a plane whose axis is ordinary, by 094g.

Assigning an edge at every blocker determines the record for
the contact solver. Each repeated interior needs a common
endpoint of two edges, necessarily different edges since the
normals must be in different planes. Thus its octant is fixed.
Two such slots of a single side must use different octants.
Fill each unassigned slot with a fresh interior using the
required endpoint. At each step of the [generator](all_plane.cpp)
take just the least possible next edge in each orbit under
the octant permutations fixing all edge types assigned so far.

Use the 092c contact solver of the full case of
[107m §2](107m-two-interiors-at-thirteen.md) including the
checks there on ordinary neighbours and ordinary extra pairs.
All selected rays are plane rays, so no additional selection
test involving a selected interior is needed. There are no
unresolved graphs or interval tests.

| s | Markings | Records | Nodes | Branch rows |
|---:|---:|---:|---:|---:|
| 7 | 164 | 11,824 | 1,751,420 | 1,105,477 |
| 8 | 948 | 345,619 | 13,293,155 | 8,553,862 |
| 9 | 1,279 | 1,743,036 | 23,840,048 | 15,404,080 |
| 10 | 456 | 1,138,127 | 6,218,575 | 3,854,857 |
| 11 | 66 | 129,241 | 274,113 | 146,427 |

## 3. Replay

Use Bash, Python 3 and a C++20 compiler with assertions enabled.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/allplane.XXXXXXXX")
python3 -B all_plane.py "$w" 29 13
for s in {7..11}
do
    awk -v j="$s" '$1==j' "$w/words" | "$w/gen" stream | "$w/run13"
done
~~~
