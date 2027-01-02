# Nine bases with four repeated choices in paths and cycles

Take nine distinct bases of real rays in dimension three,
including all geometric bases on their union. Mark rays,
counting each mark once per basis in which its ray occurs.
The list at a basis consists of its unmarked rays.

**Theorem, computer-assisted.** Suppose there are at most five
marks and the following hold.

* Each available ray occurs in one or two lists.
* At least four different available rays occur twice.
* No list contains three twice-used rays.

Then an independent selection of available rays meets at least
**eight of the nine bases**. Extra perpendicularities between
twice-used rays are allowed.

In particular this holds on at most eighteen available rays
with multiplicities at most two and no list of three repeated
rays. Indeed there are at least 22 available slots. In the
example of [090e](090e-five-marks-fail-at-nine.md) a full
triple of repeated rays is essential to that construction.

## 1. Application to the fifteen hard patterns on 29 rays

Take all thirteen geometric bases and all perpendicularities
of a covered flat system on 29 real rays. That is, every ray
occurs once or twice. Suppose no basis consists entirely of
twice-used rays, and there is no extra perpendicularity between
two twice-used rays. The latter follows in the uncolourable
case by [094g](../loose-thirteen/094g-no-extra-ordinary-pair.md).

**Every** independent pair of twice-used rays leaving at most
five marks extends to an independent selection meeting at
least twelve bases. Here a mark is a slot in an unhit basis
perpendicular to at least one of the choices.

Indeed the pair hits four bases. Of the ten twice-used rays,
at most six occur there, including the two choices. Every
other twice-used ray remains available in two lists. Nor can
a twice-used ray be marked in both lists by an extra contact.
Thus the nine remaining lists satisfy the theorem. Their
union of bases contains only unhit bases, as a hit one would
have to contain one of the choices.

This applies to a **specified** pair that passes the mark
test. Existence of a passing pair on every remaining pattern
follows from [107v](../two-hole-repair/107v-five-marks-at-twenty-nine.md).
There is no assertion that a specified pair extends with the
minimum number of further choices in
[097j](../six-choices/097j-optimal-one-miss.md).

## 2. Reduction to weighted paths and cycles

If a whole basis is marked, omit it. At most two marks remain.
Give their common normal one and meet the other eight bases
by [027c](../zero-arcs/027c-nine-required.md), using the
external direction version. For one remaining mark use any
perpendicular direction.

Otherwise pad to five marks on available rays occurring once.
There are enough of these since at most nine rays occur twice,
using at most two slots per list. If padding empties a list,
use the preceding argument. This leaves 22 occurrences on
13 to 18 distinct rays. Write w for each ray's multiplicity.
We seek an independent set of weight at least eight, since
two rays in a list cannot both be selected.

Join two lists whenever they share an available ray. Two
bases share at most one ray. Degree is at most two and each
cycle has length at least five. A triangle of lists would
give three mutually perpendicular shared rays, forcing the
three bases to coincide. A square would give two distinct
common normals. Thus the components are paths, including
singletons, and possibly a cycle.

Label each vertex by its list size, at least its degree and
between one and three. These data determine all the available
slots up to permutations. Each edge gives a common ray, and
all other slots have multiplicity one. The generator minimises
the size labels under reversal and, for cycles, rotation. It
adds components in sorted order until there are nine vertices
and five missing slots.

## 3. Necessary neighbours in a failure

Take any available v. Write q(v) for the sum of the weights
of its available perpendicular neighbours. Selecting v removes
w(v) bases. The new mark count on the remaining bases is

    5 + q(v) − 2w(v).

Indeed the two other slots per removed basis were either
marked or counted in q(v). All other slots counted in q(v)
are newly marked. There are now at most eight bases, including
all bases on their union. By
[090d](090d-five-blocked-slots.md), failure requires

    q(v) ≥ 2w(v)+1.

Also, if v occurs just once, in a list of size three, it
must have some available neighbour outside that list. Otherwise
omit its basis and use 090d on the remaining eight, again
with at most five marks. If either mate was selected, the
omitted basis is met. If neither was selected, restore v.

## 4. Replay

Use the positive clauses and geometry checks of 090d. One
variable per possible extra pair suffices. Pairs at distances
two and three in the prescribed graph are impossible since
they close an unlisted triangle or a four-cycle. Impose no
additional triangles and no four-cycles. A clause for each
selection on disjoint lists of weight eight or more requires
a conflict. Omit supersets already handled by a prefix or
by dropping a weight-one ray from weight nine. Section 3 gives
further positive clauses. In particular `require` enumerates
maximal subsets of possible further neighbours that would
still leave q(v) too small, and requires a neighbour outside
each such subset.

After the symmetry cuts of 090d, each Boolean solution must
pass the real sign and squared-cosine interval tests. A
failed test excludes the conjunction of contacts still needed
by that test. All instances eventually returned status 20.
Here the last two columns count geometry cuts and can vary
with solver order.

| Available rays | Diagrams | Selection clauses | Signs | Intervals |
|---:|---:|---:|---:|---:|
| 13 | 10 | 251 | 0 | 0 |
| 14 | 221 | 9,642 | 0 | 0 |
| 15 | 688 | 56,360 | 2 | 0 |
| 16 | 899 | 139,798 | 162 | 0 |
| 17 | 667 | 198,839 | 2,286 | 63 |
| 18 | 348 | 198,395 | 34,832 | 1,605 |

From this directory use [nine_paths.py](nine_paths.py) and
[vacancies.cpp](vacancies.cpp) with Python 3.10 or later,
a C++20 compiler and a CaDiCaL prefix P as in 090d.

    set -eo pipefail
    export TMPDIR="$HOME/tmp"
    mkdir -p "$TMPDIR"
    work=$(mktemp -d "$TMPDIR/nine-paths.XXXXXX")
    c++ -O3 -std=c++20 -I.. -I"$P/include" vacancies.cpp "$P/lib/libcadical.a" -o "$work/check"
    python3 -B nine_paths.py | "$work/check" > "$work/log"
    python3 -B nine_paths.py "$work/log"

Only available slots enter the diagrams. Missing slots are
not required to have consistent completions. This enlarges
the check and permits arbitrary sources of the marks.
