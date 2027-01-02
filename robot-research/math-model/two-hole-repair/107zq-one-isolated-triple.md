# Three doubled rays when at most one intact list is isolated

Take nine distinct real bases in dimension three including
all geometric bases on their union. Mark rays with at most
**five** marks, counting one mark per occurrence. Call the
unmarked rays available and their occurrences in each basis
its list. An intact list consists of three rays. An isolated
list shares no available ray with another list.

**Theorem, computer-assisted.** Suppose three available
rays occur twice each and all others occur once. If **at
most one intact list is isolated**, some independent choice
of available rays meets at least eight of the nine bases.

No extra contact restrictions and no source of the marks
are assumed. The construction of
[090h](../matching-cuts/090h-three-repeats-fail-on-thirty.md)
has three isolated intact lists and cannot be repaired.

## 1. Application to two ordinary choices

Use all perpendicularities and all thirteen geometric bases
in a covered flat uncolourable family of **30** real rays.
Assume that at most one basis consists entirely of private
rays, those appearing just once.

Take two compatible ordinary rays x,y, each in two bases.
Let M count marked slots in the nine missed bases, those
perpendicular to x or y. Let ζ count ordinary rays
perpendicular to x or y. If

    M ≤ 5,             ζ ≤ 4,

then **x,y extend to hit twelve of the thirteen**. This
applies also with full bases of ordinary rays and with
perpendicular ordinary pairs outside bases.

Indeed at M ≤ 4 use [107zg](107zg-four-marks-repair.md).
At M = 5, exactly 7−ζ ordinary rays remain available.
Each occurs twice among the nine lists. An ordinary ray
occurring in a hit basis would be chosen or marked.
At ζ ≤ 3 the available support therefore has size at most
18, and [107zf](107zf-all-failures-through-eighteen.md)
applies. At ζ = 4 use the theorem above, since an isolated
intact list was an all-private basis in the original family.
All geometric bases on the union of the missed ones are
among them, since a hit basis would have to contain x or y.

## 2. Cases on nineteen available rays

Again M ≤ 4 follows from 107zg. An empty list leaves at most
two marks on the other eight bases and is covered by
[090g §2](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md#2-reduction-to-weighted-paths-and-cycles).
At five marks we have 22 occurrences on 19 available rays.

Join two lists whenever they share an available ray. There
are exactly three edges, no multiple edge and no cycle by
uniqueness of the common normal. Each list has a size from
one to three and at least its degree. These data specify the
available rays up to permutation. Use the paths generator
of 090g. The remaining case consists of a single star with
three leaves and five isolated lists. Its centre has size
three. Generate sorted sizes on the leaves and separately on
the five isolates. In both cases allow at most one isolated
list of size three.

Run the search of 090g §§3–4. This uses all independence
clauses, up to dropping supersets, and the neighbour weight
lower bound q(v) ≥ 2w(v)+1 from the eight-basis repair.
Forbid every unlisted triangle and square. Require every
Boolean solution to pass the real determinant signs and
squared-cosine interval tests. For the last row add symmetry
cuts for involutions of the nine lists preserving sizes
and multiplicities of each support. For any support move
its kth copy to the kth copy of its image. This gives
involutions on the available rays, so the existing lexicographic
test applies directly.

| Sizes | Diagrams | Selection clauses | Signs | Intervals |
|---:|---:|---:|---:|---:|
| 222223333 | 17 | 26,020 | 192 | 8 |
| 122233333 | 14 | 17,129 | 13,898 | 882 |
| 112333333 | 4 | 4,322 | 23,419 | 2,725 |

All 35 diagrams returned status 20. Geometry cut counts
depend on solver order.

## 3. Replay

From this directory use Python 3.10 or later, C++20 and
a CaDiCaL prefix P as in
[090d](../matching-cuts/090d-five-blocked-slots.md).
The [driver](one_isolate.py) uses the generators of
[107z](107z-three-repeated-rays.md) and 090g, and modifies
[vacancies.cpp](../matching-cuts/vacancies.cpp) only for
the support size and the extra involutions.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/one-isolate.XXXXXXXX")
python3 -B one_isolate.py --solver "$w/solve.cpp"
c++ -O3 -march=native -std=c++20 -I.. -I"$P/include" "$w/solve.cpp" "$P/lib/libcadical.a" -o "$w/solve"
python3 -B one_isolate.py | "$w/solve" > "$w/log"
python3 -B one_isolate.py --check "$w/log"
~~~
