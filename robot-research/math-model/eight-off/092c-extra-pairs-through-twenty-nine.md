# Nine bases avoid any extra pair through order 29

**Theorem, computer-assisted.** Take a ray-critical KS system
of N ≤ 29 distinct real rays in dimension three, imposing all
perpendicularities and geometric bases. If x,y are perpendicular
with no basis together, then

    r(x) + r(y) ≤ T−9,                                           (1)

where r counts occurrences in the T bases. Equivalently, at least
nine bases contain neither end of any such **extra pair**. This
also holds on 30 rays for T ≥ 14.

Thus for N ≤ 29 any ray of multiplicity T−10 has only **private**
extra neighbours, i.e. rays occurring just once. Its neighbours
in its bases can still be twice used by
[092b](092b-perpendicular-multiplicities.md). At T = 13 the
threefold rays can therefore meet other shared rays only
through their own bases.

## 1. Reduction

Use [092](092-nine-off-a-frame-at-fifteen.md) for T ≥ 15.
As in 092b we have T ≥ 12 and r ≤ T−10. For an extra pair
the third axis of their frame is absent. At least eight bases
avoid this frame by [057zj](../large-stars/057zj-eight-off-frame.md).
If exactly eight do, order the pair by decreasing multiplicity.
The possibilities at T = 12,13,14 respectively are

    220,       320,       420 or 330.

By [047f](../interior/047f-fourteen-interiors.md), counting
the interiors, axes and old pairs gives N ≥ 17 + 2(T−8).
Moreover if x has r = T−10 its degree is at most N−21 by
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md),
whereas this extra pair forces degree at least 2r+1.

Thus 220 starts at 26, 320 at 28, 420 at 30 and 330 at 29.
For 220 at 29 use [066j](../flat-cycles/066j-no-ordinary-extra.md).
We do not need a global nonexistence result at any order.

## 2. Two tests used with the eight-base search

Use the frame and extra-pair enumeration of 092 §§2–4.
Add the following deductions. All of them apply also when
the whole frame is present, for use in further searches.

**Select an axis and one further ray.** For a present
axis x its entire neighbourhood is known from the frame.
Let U be the union of the bases missing x, and H the
neighbours of x in U. When r(x) = T−10 and |U| ≤ 25,
require |H| ≥ 2 by
[089](../ten-bases/089-no-forced-one-on-25.md) and
[036](../frame-average/036-ten-bases-always-colour.md).
Otherwise one can colour U avoiding H, add x and restore
the omitted rays at zero.

For every ray v compatible with x and distinct from it,
let V be the union of the t = T−r(x)−r(v) bases left
after selecting both. If t ≤ 8, or t = 9 and |V| ≤ 22,
at least three rays of V perpendicular to x or v must
span three dimensions. Indeed use
[090](../matching-cuts/090-three-independent-neighbours.md)
or its same proof with
[056bz](../base-types/056bz-nine-on-twenty-two.md).
The bases left are all geometric bases on V since it
contains neither x nor v. A planar set of forbidden
rays could be avoided by selecting its normal and then
restricting the result to V.

In particular V must contain a neighbour of x that
is not perpendicular to v. Also reserve for v at least

    3 − |V ∩ (H ∪ mates(v))|

extra neighbours, where mates share a basis with v.
Use a maximum over all tested axes. The T = 14 run also
checks at an axis with ten bases away that it has at
least 19 nonorthogonal companions, or 20 for at most
two bases away touching its plane. Both follow from 091m.

**A private ray with only one extra neighbour.** At
T = 12,13 use [030e](../active-extension/030e-nineteen-companions.md)
to impose degree at most N−20 everywhere. For r(x) = T−10
use degree at most N−21 and at least 24+2r(x)−N shared
mates by 091m. Call the number of these mates z(x).

Suppose w is private with sole extra neighbour y,
and y is perpendicular to some x of multiplicity T−10.
Then w is not perpendicular to x, since otherwise wy
would be in a basis. Nor can w have a mate perpendicular
to x, by uniqueness of the common normal to w and x.
Let p count private slots in the basis of w. Deleting
this basis when selecting x leaves nine bases, still
forbidding x, since w can restore its own basis if
needed. By [091w §2](../cubic-zero/091w-twenty-active-at-nine-bases.md),

    deg(x)+p ≤ N−21,       z(x) ≥ 24+2r(x)+p−N.

Indeed those nine bases have to cover at least 23 rays
including at least 20 nonorthogonal to x. By
[056by12](../base-types/056by12-three-labels-at-five.md)
at most one ray perpendicular to x can repeat there, and
then only twice. No slot perpendicular to x was removed
by deleting w's basis. Thus require

    Σ_{mates u of x} (r(u)−1) − z(x)
        + Σ_{extra neighbours u of x} (r(u)−1) ≤ 1.

Failure of any of these necessary tests forces a second
extra neighbour at w. The solver uses lower bounds on
degrees and on the last sum while further extra pairs
may still be added.

## 3. Counts and replay

| Key | Words | Records | Nodes | Rows | Interval tests | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|
| 22026 | 72 | 4,210,617 | 55,931 | 38,195 | 0 | 0 |
| 22027 | 132 | 6,474,796 | 36,058,276 | 24,573,896 | 0 | 0 |
| 22028 | 164 | 5,164,461 | 328,055,588 | 223,426,924 | 0 | 0 |
| 32028 | 252 | 42,329,993 | 26,587,084 | 17,418,738 | 0 | 0 |
| 32029 | 423 | 58,180,034 | 334,467,167 | 222,925,309 | 0 | 0 |
| 42029 | 80 | 12,770,461 | 18,028,576 | 7,093,084 | 0 | 0 |
| 42030 | 252 | 46,976,866 | 129,312,303 | 69,172,453 | 0 | 0 |
| 33029 | 67 | 9,581,489 | 9,096,648 | 4,351,966 | 0 | 0 |
| 33030 | 198 | 36,560,981 | 70,186,890 | 40,808,681 | 0 | 0 |

The 42029 row is redundant by §1. The
[driver](residual.py) uses the [two-selection test](two_choices.inc)
at all three base counts, adding the
[private-ray test](one_extra.inc) at twelve and thirteen.
The old T = 14 run had a redundant skip for multiplicity
below one. Every generated ray belongs to a basis. The
public word generator reproduced all the inputs byte for byte.

~~~bash
set -eo pipefail
w=$(mktemp -d)
python3 -B residual.py "$w" 12 13 14
for key in 22026 22027 22028 32028 32029 42029 42030 33029 33030
do
    t=$((8 + key/10000 + (key/1000)%10))
    python3 -B eight.py "$key" | "$w/eight" "$key" stream | "$w/run$t"
done
~~~
