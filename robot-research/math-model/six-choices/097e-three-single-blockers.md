# Three single blockers at twelve bases

**Theorem, computer-assisted.** Let at most thirty distinct
real rays in dimension three have twelve geometric bases.
Impose all bases and perpendicularities, and suppose the
system is uncolourable. If six independent rays S meet every
basis except F, then **each axis of F has exactly one blocker
in S**. The other three choices are interior in F.

There are exactly five twice-used members of S and one private
choice p, occurring in a basis G. The bases F,G are disjoint.
There are further restrictions on p in §1.

Use [056x](../base-types/056x-twelve-through-thirty.md)
to pass to a ray-critical subset. All twelve bases remain,
and all six choices are needed by
[064zzh](../island-skeleton/064zzh-six-for-one-miss.md).
The order N of this subset lies between 26 and 30 by
[048f](../frame-budget/048f-twenty-five-rays.md).
Order 29 is already excluded by
[087f](../path-frames/087f-thirteen-bases-on-twenty-nine.md).
All rays have multiplicity r equal to one or two by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
The six multiplicities sum to eleven since each hit basis
contains just one choice. This proves the claim on p.

Each axis must have a blocker, meaning a member of S
perpendicular to it. By
[097d](097d-two-interiors-through-thirteen.md) there are
at most four blockers. For the proof of the theorem we need
only exclude **four blockers and two interior choices**.
The generator below also covers three interior choices for
further work.

## 1. Consequences for two missed bases

Assume the theorem. Let M be the five twice-used choices.
It misses F and G. If G met F it would contain an axis of F,
p and a further ray in the plane normal to that axis. Then p
would be its sole blocker in S. Replacing p by the axis would
meet every basis, impossible.

Call a slot available if it is compatible with every member of
M. If p is interior to F, M already blocks each axis of F
exactly once. **All available slots of G must then be interior
to F.** Any may replace p to give another six choices missing
only F.

Otherwise p blocks an axis f of F. It is the only blocker
there, so f is available. The only perpendicular pair across
F and G is fp since disjoint bases have at most one such
pair by [096 §1](../two-misses/096-four-centres-and-two-bases.md).
Hence f,p are the only available slots in their respective
bases. Replacing p by f in S and applying the theorem at G
shows that **each of the four other slots in F and G has
exactly one blocker in M**.

At N = 30 join bases sharing a ray. This gives five
disjoint edges for M and just one further edge since 36
slots use 30 rays. The further edge cannot join F and G,
as they are disjoint. Consequently the components have
orders 3,2,2,2,2,1 or 4,2,2,2,1,1, all paths. In particular
six disjoint edges cannot occur with such a selection.

## 2. Patterns at a frame

Use the notation of 097d. Let h count selected interiors.
Take h = 2 for this theorem, leaving four blockers distributed
2,1,1 across the three labels. Use
[many.py](many.py) to list patterns before assigning repeated
interior slots. The blocker data consist of an edge of the
four projective octants, an old pair flag and the multiplicity.
The octants on a side through this blocker are the ends of its
edge. At every label some blocker has a side, since otherwise
one could replace all its blockers by the axis.

Each selected interior of octant c has one or two bases.
A side through it has label i and the other interior octant
c exclusive-or i. Each label occurs at most once in this star
by uniqueness of the common normal. A wholly interior basis
through it omits any one of the other three octants. For each
of the twelve choices of an axis and a closed octant,
require a miss as in
[064p §1](../island-skeleton/064p-blockers-by-octants.md).
A miss comes from a side of that label lacking the octant or
from a wholly interior basis omitting it.

The normal on each side through a selected interior must be
unselected. As in 097d the side octants determine its sign.
Enumerate its possibilities.

* It may be the mate of a blocker in an old pair of that
  label with the required mate sign.
* It may be new, or it may repeat a previously introduced
  new normal of the same label and sign.

Every normal has multiplicity at most two, counting its old
pair when present. New normals are named by first use.

For symmetry first minimise the sorted octants of selected
interiors under all permutations of the four octants. Then
minimise the blocker edges, the decorated blocker list,
the sorted data of the selected interiors and finally the
normal choices. Each step uses just the transformations
preserving all earlier minima. For an octant permutation g,
label i goes to g(0) exclusive-or g(i). This follows from
the action of coordinate permutations and sign changes in
097b §2. Allow all permutations of identical centre records,
acting on named old mates accordingly. Rename new normals
by first use after each transformation.

## 3. Identifications and search

In each row disjoint from F record the centre and the
octants of the remaining interior slots. This identifies
the row type. For example a single remaining slot means a
side at a selected interior. Its octant fixes the label
and there is only one such side at that centre. Include
all permutations of rows of identical type.

Now [many_frames.cpp](many_frames.cpp) identifies repeated
interior slots by the same method as 097d §2, testing
distance between the rows and keeping the least increasing
list of blocks under the transformations above. If q counts
old pairs, d counts sides through selected interiors, f
counts distinct new normals on those sides and p₀ counts
repeated interior slots other than the centres, then

    N = 31 − q − (d−f) − p₀.

Indeed the eleven hit bases provide twenty-two slots apart
from their centres. Adding the six centres and the three axes
gives 31 before identifying old axes, repeated normals and
repeated interiors. In particular at N = 30 exactly one unit
is spent among these three terms.

Use the initial incidence and single-blocker tests of 097d §3.
For the contact search use the twelve-base version of
[092c](../eight-off/092c-extra-pairs-through-twenty-nine.md),
including its private-ray test. Apply also its extra-pair
bound r(x)+r(y) ≤ 3 if N ≤ 29. At N = 30 we allow extra
pairs of two twice-used rays. Forbid pairs between the six
choices. The [builder](many_build.py) permits 24 interiors
in the signed log order. This suffices even for h = 3,
since at least three axes and three blockers are present.
The 48 signed entries per plane still fit in 64 bits.

## 4. Replay

From this directory with Bash, Python 3, a C++20 compiler and
assertions enabled,

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/six.XXXXXXXX")
python3 -B many_build.py "$w"
python3 -B many.py 2 > "$w/two"
for group in under29 thirty
do
    "$w/$group" stream < "$w/two" | "$w/run12"
done
~~~

There are 8,452 patterns before assigning the normal
identifications and 15,619 after them. Records count graphs
sent to the contact solver, rows its branching nodes.
Neither run reached the interval test. The public input
generator reproduced the two-interior pattern list byte
for byte. The generated search source and the records at
order thirty also matched exactly.

| N | Records | Nodes | Rows | Unresolved |
|---:|---:|---:|---:|---:|
| 26–28 | 11,897,722 | 21,197,064 | 14,443,482 | 0 |
| 30 | 21,379 | 66,914,470 | 45,035,958 | 0 |
