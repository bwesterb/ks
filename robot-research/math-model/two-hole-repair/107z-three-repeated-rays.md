# Three repeated rays and two isolated pairs

Take nine distinct real bases in dimension three including
all geometric bases on their union. Mark five slots, marking
a ray at all its occurrences. The list at a basis consists
of its unmarked rays. Suppose every available ray occurs
once or twice, with **exactly three** occurring twice.
Join lists at their repeated rays.

**Theorem, computer-assisted.** An independent selection of
available rays meets at least eight of the nine bases under
the following three conditions.

1. Every singleton list is isolated.
2. If a list has three neighbours, at least two of them
   have length three.
3. Two isolated lists of length two have **no perpendicular
   contact between them**.

There are nineteen available rays. In the example of
[090h](../matching-cuts/090h-three-repeats-fail-on-thirty.md)
the path of four lists has lengths 2,3,3,2, leaving only
one isolated list of length two. Thus the last hypothesis
matters even without any full basis of repeated rays.

## 1. Application to the 29-ray case

Use the hypotheses and notation of
[107v](107v-five-marks-at-twenty-nine.md). Take **any** two
compatible ordinary rays x,y with M ≤ 5 and **ζ = 5**.
They extend to meet twelve of the thirteen bases.

Recall that every marked ordinary ray occurs just once in
the nine missed bases, and that 8−ζ = 3 ordinary rays remain
available twice. Raise M to five by marking private rays if
needed. The nine bases include every geometric basis in their
union since the two choices are absent from this union.

Write H for the original graph on bases joined at ordinary
rays. By [094e](../loose-thirteen/094e-two-pendant-neighbours.md)
every full basis has at least two pendant neighbours and
no full neighbour. Write z(x) for the number of ordinary mates
in the two bases containing x. Each z is at most three. The
indicator b of an ordinary ray joining a basis through x to
a basis through y satisfies

    z(x)+z(y) = 5+b.

A choice with z = 3 lies in a full basis and a degree-two
basis. The other two edges of its full basis must therefore
lead to pendant neighbours. These neighbours are missed,
and each has its ordinary ray marked. Its two private rays
give an isolated list of length two unless one of them
also receives a mark. When both lists have length two they
satisfy condition 3. Their two marked normals are mates in
the full basis. A contact between the lists would complete
a square.

**If b = 0**, the z counts are 3,2. All five marks are
ordinary and the two pendant neighbours above give condition
3. A singleton containing a repeated ray would then lie at
a full vertex in H with two neighbours of degree at least
two. Indeed each marked edge goes to a basis containing
both the marked ray and one of the choices. This contradicts
094e. At any list of three repeated rays the two pendant
neighbours in H have no ordinary mark since their only
ordinary ray is available. So both lists have length three.

**If b = 1**, both z counts are three. Their common ordinary
mate must join the two degree-two bases. Indeed each full
basis already uses its only possible nonpendant neighbour.
The four marked ordinary rays are exactly the ones at the
four pendant neighbours of the two hit full bases. One
additional private mark can spoil at most one pair of
pendant lists. It cannot produce a singleton with a repeated
ray since only the four isolated lists just described had
an ordinary mark. At any list of three repeated rays,
none of its three neighbours can be one of those isolated
lists. At least two therefore retain length three.

This verifies all hypotheses and proves the application.
In particular, the larger available support at ζ = 5 admits
a separate argument from the case ζ ≤ 3 of
[107x](107x-five-duplicated-rays.md).

## 2. Checking the theorem

An empty list is harmless as in
[090g §2](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md).
Otherwise the graph on the lists has three edges and girth
at least five, so is a forest. It consists of paths or a
three-leaf star and isolated vertices. As in 090g put a
tag between the degree and three at each vertex, at least
one, requiring sum 22. These are the list lengths. Keep
conditions 1 and 2, and at least two isolated lists of size
two. Order arms of the star by tags. Minimise path tags
under reversal and sort paths.

Use the checker of 090g, allowing support size nineteen and
adding [a single existence constraint](two_doubles.inc).
Take a witness variable for every unordered pair of isolated
lists of size two. Require at least one witness, each forbidding
all contacts between its two lists. This preserves the list
symmetries. All systems returned status 20.

| Nontrivial components | Systems | Selection clauses | Signs | Intervals |
|:---|---:|---:|---:|---:|
| Three paths of order 2 | 5 | 7,460 | 16 | 8 |
| Paths of order 3 and 2 | 17 | 24,044 | 1,171 | 91 |
| Path of order 4 | 12 | 16,776 | 1,440 | 43 |
| Star | 4 | 5,736 | 1,545 | 61 |
| Total | 38 | 54,016 | 4,172 | 203 |

From this directory use [three_repeats.py](three_repeats.py)
with the CaDiCaL installation prefix P of 090g. The last
two columns may depend on solver order.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/three-repeated.XXXXXXXX")
python3 -B three_repeats.py --solver "$w/check.cpp"
c++ -O3 -march=native -std=c++20 -I.. -I"$P/include" \
    "$w/check.cpp" "$P/lib/libcadical.a" -o "$w/check"
python3 -B three_repeats.py | "$w/check" > "$w/log"
python3 -B three_repeats.py --check "$w/log"
~~~
