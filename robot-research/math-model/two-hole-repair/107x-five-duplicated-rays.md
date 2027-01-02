# Five duplicated rays always suffice on nine bases

Take nine distinct real bases in dimension three including
all geometric bases on their union. Mark rays, counting at
most five marks with occurrences counted separately. The
available list at a basis consists of its unmarked rays.
Independence means pairwise nonorthogonality.

**Theorem, computer-assisted.** Suppose each available ray
occurs once or twice and **exactly five** occur twice. Then
an independent selection of available rays meets at least
eight bases. This allows a list with three repeated rays,
including two such lists meeting one another.

The exact count matters. At six duplicated rays the three
weighted obstructions of
[090f](../matching-cuts/090f-smallest-nine-basis-failures.md)
show that repair can fail. The present theorem does not
assume that two duplicated rays sharing no list are
nonorthogonal.

**Corollary.** For multiplicities at most two and **four
marks**, failure requires at least nineteen available rays.
Indeed [107w](107w-two-stars.md) leaves only order eighteen
to check. There are then 23 available slots, giving exactly
five repeats.

## 1. The six remaining shapes

If any list is empty, omit that basis. At most two marks
remain and repair follows by prescribing their common normal
at one as in
[090g §2](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md).
Pad to five marks on rays of weight one. There are enough
since the five duplicates occupy just ten slots. We are left
with seventeen distinct rays and total weight 22.

Join lists at their repeated rays. The graph is simple, with
nine vertices, five edges, maximum degree three and girth at
least five. The case without a degree-three vertex follows
from 090g. Otherwise there can be no cycle since that would
use all five edges.

If two degree-three vertices occur, they must be adjacent
and together use every edge. Otherwise the unique one has
three arms of positive length. They use three, four or
five edges. The remainder is a disjoint union of paths.
This gives the following complete check. Arm lengths and
other path lengths count **edges**. Omit isolated vertices
from the table.

| Arms | Other paths | List systems | Selection clauses | Signs | Intervals |
|:---|:---|---:|---:|---:|---:|
| 1,1,1 | 1,1 | 51 | 15,008 | 5,711 | 1,976 |
| 1,1,1 | 2 | 71 | 21,356 | 4,254 | 797 |
| 1,1,2 | 1 | 128 | 37,527 | 933 | 26 |
| 1,1,3 | – | 85 | 26,079 | 1,666 | 242 |
| 1,2,2 | – | 74 | 22,089 | 490 | 13 |
| Two adjacent centres | – | 23 | 6,967 | 176 | 0 |
| Total | | 432 | 129,026 | 13,230 | 3,054 |

Tag each vertex by a list size from one to three, at least
its degree, requiring sum 22. Order same-length arms by
their tag sequences starting next to the centre. Order
each separate path up to reversal and sort the sequences
for equal lengths. With two adjacent centres sort the
two pendant tags at each centre and order the two pairs
of tags.

Each edge gives one repeated ray. Fill each remaining slot
with a new ray. Use the same tests and solver as 090g §§3–4.
In particular, failure requires a conflict in every selection
of disjoint list supports of total weight at least eight.
Every system returned status 20, with no unresolved geometry.
The last two columns can vary with solver order.

Use [full_stars.py](full_stars.py) here, with P as in 090g.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/five-repeated.XXXXXXXX")
c++ -O3 -march=native -std=c++20 -I.. -I"$P/include" \
    ../matching-cuts/vacancies.cpp "$P/lib/libcadical.a" -o "$w/check"
python3 -B full_stars.py | "$w/check" > "$w/log"
python3 -B full_stars.py "$w/log"
~~~

## 2. Specified matchings on 29 rays

Take the covered flat uncolourable family of
[107v](107v-five-marks-at-twenty-nine.md) with thirteen
geometric bases. **Every** pair of nonorthogonal ordinary
rays leaving M ≤ 5 marks and ζ ≤ 3 extends to an independent
selection meeting twelve bases. Here ζ counts ordinary
neighbours of the two choices, counting a common neighbour
once. For ζ ≤ 2 use 107w §4. At ζ = 3 the nine missed
bases have exactly 8−ζ = 5 repeated available rays by
107v §1, giving this theorem.

There is such a pair on at least 56 of the 60 remaining
patterns. To extend the 51 completed runs at limit three
in 107v, use the same [checker](few_marks.py) for the next
five lines after building the program as there.

    python3 -B few_marks.py "$w" --limit 3 --only 342 344 345 423 424

These checks used respectively 2,577,293, 2,425,591,
428,091, 1,508,287 and 580,570 conflicts, again with no
candidate. This leaves 331, 336, 347 and 349 outside the
present existence check. That last qualification concerns
the existence of the special pair. The optimal one-miss
selection in [097j](../six-choices/097j-optimal-one-miss.md)
holds on every pattern.
