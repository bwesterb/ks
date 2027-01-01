# Seven choices at thirteen bases need an interior

**Theorem, computer-assisted.** Let X be 29 distinct real rays
in dimension three with all perpendicularities and all thirteen
geometric bases. Suppose X is ray-critical uncolourable and flat,
meaning that no ray is in more than two bases. If S is any
independent set of seven meeting every basis except F, then
**at least one member of S has all three coordinates nonzero
in F**. This includes any number of shared axes of F.

Each ray is in a geometric basis by criticality. Conversely,
if all rays are covered, criticality follows here from
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
Since S hits twelve bases, it consists of five ordinary rays
of multiplicity two and two private rays of multiplicity one.
There is no restriction on the graph of intersections of the
bases beyond flatness.

## 1. One doubled edge

Suppose all seven choices are blockers, meaning that each lies
in a coordinate plane of F. Use the four projective octants
of [097b §2](../six-choices/097b-six-blockers-through-thirty.md).
Label them 0 when all signs agree and i when the sign at i
differs from both others. A basis through an axis other than F
has that axis, a blocker, and its perpendicular mate in the
plane. Call this an old pair. Each other basis is a side with
one blocker and two interiors, since it avoids all axes and
has a member of S. Consequently every plane ray besides the
axes is either a blocker or the private mate in an old pair.
No other unselected plane ray would occur in a basis.

The octants of the two interiors in a side give an edge of the
complete graph on four octants. For the plane perpendicular to
axis i they are 0 and i if the blocker's two nonzero coordinates
have opposite signs and the complementary pair otherwise.
Both signs must occur **on sides** in each plane. Otherwise
select the closed octant missing all side blockers in that
plane and restrict to rays nonzero on axis i. This hits F and
all other bases by [064p §1](../island-skeleton/064p-blockers-by-octants.md).

Thus six types occur among seven blockers. Label the doubled
edge 01 using coordinate permutations and sign changes. Its
two blockers need only have one side **between them**. Either
one may be private in an old pair and occur in no side. At
each of the five other edges require at least one side.

## 2. Repeating interiors

Every repeated interior occurs twice. Record the two blockers
in its two sides. Their edges meet at the octant of the interior,
and cannot be the two copies of 01 since a plane contains just
one normal perpendicular to an interior. Each pair can be used
only once by uniqueness of the common perpendicular.

There are 16 eligible pairs. Put p for the number used and q
for the number of old pairs, with q at most three by flatness.
Counting interiors n and all rays gives

    n = 2(12−q)−p,        29 = n+10+q,        p+q = 5.

[seven_blockers.py](seven_blockers.py) lists the subsets of
sizes one through five, up to permutations of the octants
preserving 01 and interchange of the two copies of 01. This
gives 997 lists, of which size one is unnecessary.

At each blocker match any subset of the repeated interiors at
one endpoint of its edge to any equally large subset at the
other endpoint, to put them in the same sides. Add a fresh
interior for each unmatched slot and allow further sides with
two fresh interiors. Independently allow an old pair with the
blocker. Require total multiplicity one or two and impose the
order and sign counts above. Before the multiplicity check
the partial matching can use up to five rows, as a blocker
occurs in at most five eligible pairs.

## 3. Contacts and replay

Use the generator of 097b with the changes of §§1–2 and the
same contact solver as 097b §§3–4. In particular we impose the
axis contacts and all basis pairs and use its degree, untouched
basis, triangle and square tests. Interior multiplicity here
is at most two and n at most nineteen. A further perpendicular
pair must be between interiors of different octants or between
an interior and a plane ray of compatible sign. All these cases
are covered by the same solver. There are no terminal graphs
requiring an interval test.

| Basis assignments | Records | Nodes | Branching nodes | Unresolved |
|---:|---:|---:|---:|---:|
| 582,498 | 70,668 | 17,109,860 | 10,942,830 | 0 |

Assignments count calls before checking the exact order. For
replay use Bash, Python 3 and a C++20 compiler with assertions
and the undefined behaviour sanitizer.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/seven.XXXXXXXX")
python3 -B seven_blockers.py "$w"
"$w/sides" 13 stream < "$w/words" | "$w/run13"
~~~
