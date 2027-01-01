# At twelve bases on thirty covered rays, no matching of five

**Theorem, computer-assisted.** Use all perpendicularities and
all geometric bases on thirty distinct real rays in dimension
three, each covered by a basis. If the family is uncolourable
and has exactly twelve bases, its graph joining bases that share
a ray has **matching number at most four**.

Equivalently every independent set contains at most four of
the rays used twice. This restriction applies regardless of
how many other rays are selected.

## 1. Two possible graphs

Deletion of a covered ray loses a basis. As in
[066k](../flat-cycles/066k-no-ordinary-extra-through-thirty.md)
the system is ray-critical, the multiplicities are one or two,
and rays occurring twice have no perpendicularity outside a
common basis with one another. Call these six rays ordinary
and the other 24 private. The six ordinary rays give six edges
on the twelve bases. Distinct bases share at most one ray.
A matching therefore gives independent ordinary choices, and
a perfect matching would colour the family.

Take five disjoint edges. There is only one further edge.
It can join an unmatched vertex to a matched one, or join
vertices of two different matched edges. Thus the graph is a
union of paths, of orders

    3,2,2,2,2,1     or     4,2,2,2,1,1.

For **each** matching of five let S be its five ordinary rays.
Each slot of each of the two remaining bases has to be
perpendicular to a member of S. Otherwise one further choice
would hit eleven bases, contrary to
[097f](../six-choices/097f-no-six-at-twelve.md).

In the first graph the four separate edges alone must block the
entire isolated basis and both private slots in each end basis
of the three-vertex path. Indeed the remaining choice can be
either of the two path edges. They have a unique common
perpendicular in the middle basis. Neither end choice can
block a private slot at the opposite end because it is already
perpendicular to that end's ordinary ray. This explains the
use of **both** matchings.

## 2. Completing the diagrams

Choose a middle vertex of the longest path and take its rays
as axes. Use [087e §1](087e-two-remaining-paths.md), with
one old side normal used at the first axis for a path of order
four, none at either shared axis for order three. The arguments
there for one through three sides of each label use the
untouched-basis bound, criticality and the path, all available
here. Every free normal on a shared axis must be private by
066k. The third axis may have a repeated free normal.

Use the side words, octant tests and identifications of
[087c §2](087c-cycles-at-twenty-nine.md). Identify enough pairs
of interior slots to give thirty rays. Insist that the component
orders match, that at least fifteen rays are interior, and apply
the initial degree and neighbour bounds of
[092c](../eight-off/092c-extra-pairs-through-twenty-nine.md).
In particular the sum of degrees in a basis is at most 18 by
[047f](../interior/047f-fourteen-interiors.md), and an ordinary
ray without ordinary mates needs at least two extra neighbours
by 066k §1.

Use the contact search in 092c, with exactly twelve bases and
with ordinary-to-ordinary extra pairs forbidden. Add a row
for each slot outside each matching of five. It is satisfied
if the slot is already blocked. Otherwise its options are
the still possible perpendicularities from that slot to the
matching. If one of these rows, or an ordinary degree row, is
a singleton it can be used before searching for a shorter
colouring row. The same row checks are repeated on descendants.

| Path orders | Forms | Nodes | Branch rows | Unresolved |
|:---|---:|---:|---:|---:|
| 322221 | 151,435 | 6,228,679 | 4,218,308 | 0 |
| 422211 | 186,157 | 52,335,802 | 37,329,732 | 0 |

## 3. Replay

Use Bash, Python 3, assertions and a C++20 compiler in this
directory. [other_orders.py](other_orders.py) prepares the
inputs and both stages of the check. The numbers 49 and 41
select word generators from 087e.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
work=$(mktemp -d "$TMPDIR/five.XXXXXXXX")
python3 -B other_orders.py "$work" --five
cd "$work"
./filter 49 30 322221 <w49 | ./run12
./filter 41 30 422211 <w41 | ./run12
~~~

The generated C++ sources and word lists match those of
the calculation byte for byte.
