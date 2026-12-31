# Degree profiles and both angular quarters at 39 contacts

**Theorem, computer-assisted.** Suppose real rays in dimension
three are uncolourable with exactly eleven geometric bases and
39 contacts. Impose every perpendicular pair and geometric base.
As before a contact is a pair of disjoint bases containing a
perpendicular pair across them. Discard all uncovered rays.

* Each ray has an extra neighbour in **each** quarter of the
  projective circle in its perpendicular plane, cut by its
  two base mates.
* The numbers of rays with two, three and four extra neighbours
  are respectively

      (21+h, 12−2h, h),       0 ≤ h ≤ 3.

Thus at least six rays have exactly three extra neighbours.
There are 33 covered rays in all. In particular these conditions
are necessary at **any order** to attain equality in
[057za](057za-negative-sixth-harmonic.md).

By [057zc](057zc-no-cubic-at-thirty-nine.md) and
[057zd](../azimuth-order/057zd-five-untouched-bases.md)
the bases are disjoint, and the number m at each ray is in
{2,3,4}. Counting twice the 39 contacts gives the formula
above with h ≤ 6. This note uses both the harmonic estimate
and the angular prices of 057zc, adding a simultaneous
four-mark calculation.

## 1. Prices and summation

Use r, Φₓ, Sₓ of 057zc §§1–2. In particular 0 ≤ r ≤ 2.51.
The same argument gives

    10⁶ ≤ Σₓ (Sₓ + g(Φₓ−31100)) + g(33·31100−10⁶−42210r)
                      + μ(473/8+5r²/4).

Use the following two sets of parameters.

| r | μ | g | C₂ | C₃ | C₄ |
|---|---:|---:|---:|---:|---:|
| ≤ 1.53 | 567 | 0.02575 | 27054 | 33550 | 38510 |
| ≥ 1.53 | 571 | 0.06830 | 27035 | 33570 | 38545 |

Use the turn weight (10−19s)₊ as in 057za. In the coefficient
order of 057zc, the antisymmetric part of M uses

    1187 10398 −26368 −20331 54826 77838 12657 −30216 −97487 100000
    1244 10124 −25323 −19760 53098 79838 12332 −30026 −97493 100000.

The local bounds on Sₓ + g(Φₓ−31100) are

    D₂ = C₂,     D₃ = C₃ + 3770g,     D₄ = C₄ + 6075g.

For m = 2 use the two-quarter estimate in 057zc. For m = 3,4
bound Sₓ by C₃,C₄ respectively and apply Φₓ ≤ 34870,37175
from that note. If all marks lie in one quarter, we have
the stronger bounds 20500,25000,30000 for m = 2,3,4. Indeed
Φₓ ≤ 20832+7907 < 31100 then. The local checks are below.

Sum using (21+h)D₂+(12−2h)D₃+hD₄. In either row this decreases
with h. The full right side of the global inequality is convex
in r, so evaluate just at the two endpoints of each row. At h = 4
the two maxima are less than 999806 and 999842, proving h ≤ 3.
Even at h = 0 they are less than 1006101 and 1006483. Any empty
quarter saves at least 6535, so there can be none.

## 2. Four marks

The one-quarter recurrence of 057zc and the two- and three-mark
checks there still apply with the new coefficients. For four
marks using both quarters we must lower-bound the failed-comparison
probabilities and turn costs together.

**At one mark.** Apply [057x §3](057x-thirty-seven-without-sharing.md)
to either side of the mark. Write θ for the angle to the boundary
mate on this side and γ for the angle to the nearest other mark
on this side, taking γ = θ if there is none. Write δ for the
distance to the nearest mark on the opposite side, if there
is one. Use the same triangle with height cap H = 1−cos δ if
δ is present, and H = 1 otherwise.

This still subtracts only a failure of a **unique** stronger
mark. On the first side every additional mark at distance
a ≥ γ is controlled by the bound for γ, since
cos a + w sin a decreases there for w ≤ tan(γ/2).
On the opposite side at distance b ≥ δ we have b ≤ π/2−θ,
so w ≤ tan(θ/2) ≤ cos b and

    |cos b − w sin b| ≤ cos b ≤ cos δ.

These are precisely the mark comparisons used in 057x.
Thus the triangles for all marks can be used together. For
turns count every pair in different quarters once. Their
modulus is |sin(u−v)| when u,v are measured from the beginnings
of the respective quarters. As in 057za multiple turns may use
the same incidence.

**Own angles.** Bisect the four own azimuths simultaneously
on dyadic boxes of width w in the grid of 057zc, starting at
w = 2048. Use the ordered marks of the larger quarter first.
By reflecting, we may assume its first mark is at least as
close to the left endpoint as its last mark to the right.
For two marks in each quarter we may also take this distance
to be least among the four boundary distances by interchanging
quarters. Skipped boxes need only be impossible under these
weak inequalities, so equality on a boundary is allowed.

Upper-bound the sum of the raw gap masses and the mark prices
over this box. Two marks in a quarter use the pair table of
057zc. Otherwise take for each mark its largest upper price
over its own interval, independent of the opposite angle.
For the gap sum take the largest ordered corner value, using
a recurrence with two states per mark for its two endpoints.
Round all positions in a quarter with one uniform variable
as in 057zc. Each gap then rounds to adjacent multiples of w
with its mean preserved. In units 1/2²⁷ the interpolation
error per gap is bounded by

    20 w²/(16π) < 0.4 w²,

using |f″| ≤ 1/(2π) and the pitch bound of 057zc. The checker
allows floor(w²/2)+2 units, also covering gap rounding.

**Opposite angles.** For each mark the cost is the excess of
the upper price over the actual price, plus the failed-comparison
subtractions. Use the excess table of 057zc for the first part,
which remains a lower bound if the initial upper price used a
coarser interval. Triangle heights use the nearest-mark gaps
just described. To the costs add μ times the cross-quarter
turn rewards.

Subdivide the one or two opposite angles on the smaller side
together, initially at width 2048. For each such box the cost
for each larger-side mark, including its cross-quarter turns,
can be bounded separately by minimising over its opposite angle.
Bisect this last interval down to the current smaller-side
width. As in 057zc discard a branch if its lower bound already
reaches the best available bound, or is sufficient to pay the
remaining excess over C₄. If the total cost still falls short,
bisect the smaller-side box, stopping at w. Any unresolved box
there calls for subdivision of the own angles. Subdivision past
w = 1 would fail the check.

## 3. Reproduction

Run in this directory with assertions enabled.

```sh
python3 -B two_quarters.py > /tmp/ks-quarters.grid
g++ -std=c++17 -O3 four_marks.cpp -o /tmp/ks-four-marks
/tmp/ks-four-marks 1 < /tmp/ks-quarters.grid
/tmp/ks-four-marks 2 < /tmp/ks-quarters.grid
```

[The checker](four_marks.cpp) reuses the moment table,
end-price tables, unique triangles and turns of
[two_quarters.cpp](two_quarters.cpp).
Here are the numbers of boxes in the four checks for each
price row. At four marks only the own-angle boxes are counted.

| μ | Two marks | Three marks | Four, 2+2 | Four, 3+1 |
|---:|---:|---:|---:|---:|
| 567 | 160007459 | 1211947 | 84718 | 732522 |
| 571 | 119202157 | 1217035 | 96304 | 820610 |

The four-mark checks reach width 16 on the grid, with all
three possible one-quarter counts m = 2,3,4 below
20136,24877,29618, respectively.
