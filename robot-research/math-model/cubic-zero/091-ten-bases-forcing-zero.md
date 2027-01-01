# Ten geometric bases force a zero on 23 real rays

**Construction and hand proof.** There is a system of 23 distinct
real rays in dimension three with **ten geometric bases and
45 perpendicular pairs** in which a specified ray X must take
zero. Every basis is necessary. Deleting any ray other than X
allows X to be selected.

This lowers the upper bound **eleven to ten geometric bases**
for forcing a zero in [057c](../type-costs/057c-one-and-two-terminal-table.md).
For listed bases the previous upper bound was already ten.
The general lower bound is nine in both cases. This construction
is colourable. It is an obstruction to prescribing one ray,
a different problem from uncolourability.

There is also a four-terminal description. On deleting X the
four rays in its perpendicular plane admit all fifteen nonzero
binary strings, and **only 0000 is forbidden**. The squared
cosines generate a cubic field. Rigidity and the exact criterion
for coordinate fields are proved in
[091b](091b-fields-of-the-marked-system.md).

## 1. Coordinates

Take the positive root x of x³−x−4 = 0 and put

    z = √x,      s = (x+1)/2,      p = zs,      t = (x²+1)/2.

Thus x = 1.796321903… . Use the following homogeneous coordinates.
The last ray, 22, is X.

| Ray | Coordinates | Ray | Coordinates |
|---:|:---|---:|:---|
| 0 | (1,0,0) | 1 | (0,z,1) |
| 2 | (0,1,0) | 3 | (x,0,1) |
| 4 | (zt,1,−z) | 5 | (1,p,p²) |
| 6 | (1,0,t) | 7 | (t,ps,−1) |
| 8 | (0,0,1) | 9 | (−p,1,−z) |
| 10 | (2,z,−x) | 11 | (1,tz,−x) |
| 12 | (−z,2,xz) | 13 | (1,p,0) |
| 14 | (p,−1,0) | 15 | (p,−1,−xp) |
| 16 | (1,p,−x) | 17 | (1,p,zp) |
| 18 | (0,1,−z) | 19 | (1,0,−x) |
| 20 | (s,−ps,1) | 21 | (−zt,2s,z) |
| 22 | (x,z,1) | | |

The bases are

    0  1 18        2  3 19        4  5 20        6  7 21
    0  2  8        1  9 10        3 11 12
    8 13 14        9 13 15       14 16 17.

The extra pairs are

    1  4       2  6       3 15       3 16       4  6
    5 11       5 14       7  9       7 12      10 17
   16 21      18 22      19 22      20 22      21 22.

These tables can be checked by reducing products via z⁶ = z²+4.
For example (7,12) uses 2s² = t+x, and (10,17) uses
(x−1)zp = 2. The exact [checker](marked.py) also verifies
every nonedge and distinctness. Reduction to degree below six
decides equality because z has degree six. Indeed the cubic for
x has no rational root. If z had degree three, its monic
integer minimal polynomial g = Z³+aZ²+bZ+c would give

    Z⁶−Z²−4 = −g(Z)g(−Z)
             = Z⁶ + (2b−a²)Z⁴ + (b²−2ac)Z² − c².

Then a and b are even, impossible in the coefficient of Z².

## 2. Why four zeros fail

Use only the first ten extra pairs in the displayed order.
Suppose 18 through 21 all receive zero. We must choose one
member of each of the pairs 01, 23, 45, 67, where these four
strings mean pairs of single-digit labels.

* If 2 is selected, 0 and 6 are excluded. This selects 1
  and 7. Then 1 excludes 4, selecting 5. All of 3,11,12
  are excluded, by 2,5,7 respectively.
* Hence 3 is selected and excludes 15,16. If 1 is selected,
  0 and 2 are both zero, so 8 is selected. Then 9,13,15
  are all excluded by 1,8,3.
* Hence 0 is selected and 8 is zero. If 14 is selected it
  excludes 5. Then 4 is selected, excluding 6 and selecting
  7. Again 9,13,15 are all excluded, now by 7,14,3.
* Thus 13 is selected and 9 is zero. Since 1 is zero, 10 is
  selected. This excludes 17, leaving 14,16,17 all zero.

Consequently X, perpendicular to 18 through 21, must receive
zero. The extra pair (16,21) follows geometrically but was
unneeded for the implication.

## 3. Exact types and essential constraints

Run in this directory with standard Python and assertions enabled.

    python3 -B marked.py

The checker chooses the next unmet basis and tries each slot
compatible with the selections so far. The ten bases cover every
ray except X. Hence it lists complete assignments on the first
22 rays, with all other slots set to zero. There are 74, all
extending by X zero. Encode the four terminal values by weights
1,2,4,8 on 18,19,20,21, respectively. In order of increasing mask
from 1 through 15 the multiplicities are

    3  5  4  4  3  14  7  2  6  5  3  5  5  6  2.

Omitting any basis while retaining all perpendicular pairs
allows X one. So does deleting any other ray, tested by omitting
all its bases and leaving the ray at zero. Among the fifteen
extra pairs, every single omission except (16,21) permits X one.

## 4. Why arbitrarily many horizontal rays still cannot make it KS

Call 0 through 17 active. Adjoin any finite set of rays in X⊥,
imposing every new pair and basis. **Every original colouring
extends.** For an active ray i write hᵢ = X × i. It is the only
horizontal ray perpendicular to i. No two hᵢ are perpendicular.
The only repetitions are within

    {0,1},    {2,3},    {4,5},    {6,7,16}.

These statements are checked by the same polynomial arithmetic
in marked.py. Thus a new horizontal ray cannot complete a
basis on two active rays. The normal of every possible such
pair is already present. A perpendicular pair of horizontal
rays completes only with X.

Whenever a new horizontal meets an old horizontal at right
angles, give it the complementary value. It has no active
neighbours by the nonperpendicularity just checked. For a
perpendicular pair of new horizontals, give one with no
active neighbour the value one and its mate zero. Give all
other new horizontals zero. The pairs are disjoint, so these
choices suffice.
