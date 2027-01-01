# At most five independent shared rays at order 29

**Theorem, computer-assisted.** Use 29 distinct real rays in
dimension three with all perpendicularities and all thirteen
geometric bases. Suppose every ray occurs in one or two bases.
In an uncolourable family **every six twice-used rays contain a
perpendicular pair**. In particular any independent selection of
k rays meets at most k+5 bases.

Equivalently, join the thirteen bases at their shared rays. Every
matching of size six has to contain two edges whose corresponding
rays form an extra perpendicular pair. In the formal completion of
[108c](../basis-graph/108c-completing-the-pairs.md) their two
cliques intersect in one added frame.

## 1. The last case

Six pairwise nonorthogonal twice-used rays would meet twelve
different bases. Take the missed basis as frame. By
[097g](097g-moving-the-missed-basis.md), no basis consists
entirely of twice-used rays. Each axis is perpendicular to just
one of the six. These three blockers are distinct since the
common perpendicular to two axes is the third axis, which
was missed. Thus precisely three of the six are interiors.

Apply the enumeration in 097g §3 with h = 3 and without a
full basis. This uses all possible identifications of normals
and repeated interior slots as there. In particular the
three noninterior blockers can lie in bases through the axes
or occur only on sides. No extra pairs between the chosen
six are allowed. The previous proof used this version without
a full basis for h = 2 only.

| Forms after linking normals | Generator visits | Before final filter | Records | Nodes | Branch rows |
|---:|---:|---:|---:|---:|---:|
| 34,132 | 20,540,937 | 14,085,507 | 10,500,088 | 491,633,311 | 327,109,989 |

There were no interval tests and no unresolved cases. From this
directory with Bash and a C++20 compiler,

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/five.XXXXXXXX")
python3 -B near.py build "$w" simple
python3 -B near.py 3 simple > "$w/words"
"$w/simple" stream < "$w/words" | "$w/run13"
~~~

## 2. Scope for the search

Using [094e](../loose-thirteen/094e-two-pendant-neighbours.md),
there are 78 patterns left before testing extra pairs.
Run `python3 -B clauses.py` to print the actual matching
constraints in the numbering of [flat13](../flat-data/flat13.txt).
For each printed group of six rays, require at least one of
their fifteen pairs. Omit pairs already known impossible.

| Class | Patterns | With a matching of six | Such matchings |
|---|---:|---:|---:|
| No full basis | 29 | 14 | 42 |
| At least one full basis | 49 | 4 | 8 |

In the first row the incidence graph consists of three paths
and possibly a cycle. Six edges are possible exactly when just
one component has odd order. All but the one odd component
need perfect matchings. On an odd path the vacancy ranges over
every other vertex starting at the first, on an odd cycle over
all vertices. Thus the cases with several odd components
already obey this bound without constraining any extra pair.

For example line 303 has an isolated vertex, two paths on two
vertices each and a cycle of length eight. Unless the two path
rays are perpendicular, **each** alternating matching on the
cycle must supply a ray perpendicular to one of the two path
rays. Indeed [094d](../loose-thirteen/094d-internal-rays.md)
precludes extra pairs within the cycle. This forces at least
two distinct contacts with the cycle in that branch.
