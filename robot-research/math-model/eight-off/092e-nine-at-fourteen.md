# At least nine bases avoid every frame at fourteen bases and above

**Theorem, computer-assisted.** Let T ≥ 14 be the number of
geometric bases of a ray-critical KS system on N ≤ 30 distinct
real rays in dimension three. Impose all orthogonalities. At
least nine bases avoid any orthogonal frame, including one with
missing axes. Thus, writing r for basis multiplicities and
assigning zero to absent rays,

    Σ_{x in F} r(x) ≤ T−9 + 2[F present],      Σ_x r(x)² ≤ T(T−7).

For the second inequality sum the first over all geometric bases.
This lowers the threshold of [092](092-nine-off-a-frame-at-fifteen.md)
by one. In particular a basis of a fourteen-base candidate has
multiplicity sum at most **seven**.

## 1. Two profiles

Use 092 for T ≥ 15 and put T = 14. Multiplicity is at most four
by [056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
With at most one axis present the assertion follows. With two,
use [092c](092c-extra-pairs-through-twenty-nine.md). Otherwise F
is itself a basis. By [057zj](../large-stars/057zj-eight-off-frame.md)
a failure requires exactly eight bases disjoint from F, hence
multiplicity sum eight at F. Each perpendicular pair has sum
at most six by [092b](092b-perpendicular-multiplicities.md).
This leaves **422 and 332**.

By [047f](../interior/047f-fourteen-interiors.md) there are at
least fifteen interiors relative to F. The axes and the five
pairs of other mates contribute thirteen distinct noninteriors.
Thus only N = 28, 29, 30 are needed.

## 2. Exhaustion

Use 092 §§2–5 with these axis multiplicities and the two-choice
test of 092c §2. As in 092c every candidate ray occurs in a basis,
so the original skip of rays of multiplicity below one in that
test was redundant. The public word generator reproduced all
six input streams byte for byte. There were no interval tests
and no unresolved leaves.

| Key | Words | Records | Nodes | Rows |
|---:|---:|---:|---:|---:|
| 42228 | 161 | 18,417,861 | 28,363,361 | 14,931,103 |
| 42229 | 500 | 62,200,260 | 265,360,879 | 159,940,650 |
| 42230 | 887 | 74,673,136 | 1,340,763,794 | 894,224,302 |
| 33228 | 194 | 21,919,459 | 62,387,564 | 35,415,860 |
| 33229 | 591 | 67,148,665 | 484,270,394 | 312,821,361 |
| 33230 | 1,016 | 77,655,305 | 2,603,822,021 | 1,760,621,355 |

From this directory with Bash, Python 3 and a C++20 compiler,

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-14.XXXXXXXX")
python3 -B residual.py "$w" 14
for key in 422{28..30} 332{28..30}
do
    python3 -B eight.py "$key" | "$w/eight" "$key" stream | "$w/run14"
done
~~~

## 3. Shape around the heaviest rays when T = 14

Call a ray of multiplicity two ordinary and one of multiplicity
one private. A perpendicular pair of threefold rays always has
a **private** common normal in the system. Indeed by 092c it
cannot be an extra pair, and a shared third ray would violate
the new bound. The perpendicularity graph on threefold rays is
therefore triangle-free and also has no four-cycle.

If a fourfold ray X exists it is unique by
[057zk](../large-stars/057zk-two-large-stars.md). Each basis at X
has a private mate and **at most one ordinary mate**. All its extra
neighbours are private by 092c. Let z count ordinary mates and
e count extra neighbours at X. By
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md),

    29 ≤ N ≤ 30,      32−N ≤ z ≤ 4,      0 ≤ e ≤ N−29.

Furthermore z+e ≤ 4 by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
Indeed each of those neighbours accounts for a separate one
of the ten bases off X that meets X⊥. At least six avoid X⊥.

If there are also h threefold rays then exactly 39−N−2h rays
are ordinary by counting basis incidences. At least z are needed,
so **h ≤ 3**. Each threefold ray is compatible with X. Three
mutually compatible such rays together with X would have
weight 3+3·2 = 9, exceeding seven in
[096c](../two-misses/096c-a-bound-on-shared-rays.md). Hence if
h = 3 their graph is one edge or a two-edge path. Each independent
pair of them together with X attains weight seven and must
dominate every remaining shared ray. These restrictions can be
used at the incidence stage, with any required but undecided
extra perpendicularities recorded as alternatives.
