# No cubic ray at 39 contacts

**Theorem, computer-assisted.** Suppose a family of distinct real
rays in dimension three has exactly eleven geometric bases. Impose
all eleven and every perpendicular pair. In any uncolourable family
with **39 contacts**, the bases are pairwise disjoint and every
covered ray has **at least two extra neighbours** among the
covered rays. Thus every covered ray has degree at least four
after the uncovered rays are removed.

Write m(x) for this number of extra neighbours, those perpendicular
to x outside its own base. There is also an upper tail bound,

    Σₓ (m(x)−4)₊ ≤ 3.

In particular at most three rays have five or more extra neighbours.
Equivalently, if there is any cubic ray in the covered system, or
if the sum exceeds three, uncolourability needs **at least 40
contacts**. A contact is a pair of disjoint bases containing
perpendicular rays across the pair.

By [057za](057za-negative-sixth-harmonic.md) and
[057zb](057zb-forty-with-sharing.md), 39 contacts are necessary
and at 39 the bases must be disjoint. The new estimate combines
the degree-six vector and the local probability bound *before*
maximising. At rays with one mark in each quarter the two vector
errors can nearly cancel.

## 1. Two simultaneous bounds

Uncovered rays can always receive zero. At 39 contacts we have
33 rays with Σ m = 78. A ray with m = 0 could be used after
colouring the other ten bases by
[036](../frame-average/036-ten-bases-always-colour.md). So
1 ≤ m ≤ 10.

Use the notation of 057za. A mark at x is an extra neighbour y.
Take strengths given by absolute projections onto a uniform
direction. Let W be the event that x wins its base and some mark
is stronger, and W₀ the analogous event with one bisector mark
in each quarter. Put

    Φₓ = 10⁶ (Pr(W) + ‖V(W)−V(W₀)‖),      r = √E,

where V integrates the degree-six unit harmonic vector over
the event and E is as in 057za §1. The proof there gives

    10⁶ + 42210 r ≤ Σₓ Φₓ.                                     (1)

Here we use the certified lower bound 42210661 in units of
10⁻⁹ from 057za §4. From the same section use the following
upper bounds for a *single* quarter's contribution before
combining the two vectors.

| Marks in quarter | 0 | 1 | 2 | ≥ 3 |
|---|---:|---:|---:|---:|
| Upper bound | 7907 | 16343 | 18527 | 20832 |

These include the 5000 units of 10⁻⁹ for interpolation in the
one- and two-mark cases. For k marks in a quarter each bound is
at most 16343 + 2245(k−1). There are 66 quarters and 78 marks.
Consequently

    r ≤ 2.51,          r ≤ 2.36 if some m = 1.                 (2)

Indeed in the second case there is an empty quarter, so the sum
in (1) is at most 7907 + 65·16343 + 13·2245.

For the other bound use Sₓ of 057za §3, with the two sets of
prices below. Its probability requires that the stronger mark
also wins its own base. The harmonic payment and turns are as
in 057za, with weight (10−19s)₊. We have

    10⁶ ≤ Σₓ Sₓ + μ (473/8 + 5r²/4),                         (3)

since (11/4)(121/2−39) = 473/8.

## 2. Local prices and summation

Use the row according to r. Either works at 1.60.

| Row | Range | μ | g | a | b | d |
|---|---|---:|---:|---:|---:|---:|
| 1 | r ≤ 1.60 | 555 | 0.02465 | 27132 | 6421 | 6232 |
| 2 | r ≥ 1.60 | 550 | 0.06360 | 27136 | 6591 | 6325 |

For the antisymmetric part of M in 057za §3 use the coefficients
in this order,

    (1,0), (2,0), (2,1), (3,0), (3,1), (3,2), (4,0), (4,1), (4,2), (4,3).

    1    1794 4837  −2493  −9770  4516 100000 7007 −7697 −42766 −38859
    2    1658 6025 −10832 −12138 16418 100000 8412 −7829 −67740  −3067

The local inequality is

    Sₓ + g(Φₓ−31100) ≤ a + b(m−2) − d[m=1] − 1600(m−4)₊.      (4)

Its verification follows in §3. Summing and applying (1) and (3)
gives

    10⁶ ≤ 33a + 12b − saving + g(33·31100−10⁶−42210r)
                 + μ (473/8 + 5r²/4),

where saving is d times the number of rays with m = 1 plus 1600
times the upper tail sum. The right side is convex in r on each
row. For some m = 1, use saving ≥ d and the endpoints 0, 1.60
and 2.36, checking both rows at 1.60. For upper tail sum ≥ 4 use
saving ≥ 6400 and the endpoints 0, 1.60 and 2.51. The respective
maxima are below 999940 and 999965. Both cases are impossible.

## 3. Checking (4)

Run these commands from this directory, with assertions enabled.

```sh
python3 -B six.py
python3 -B two_quarters.py > /tmp/ks-quarters.grid
g++ -std=c++17 -O3 two_quarters.cpp -o /tmp/ks-quarters
/tmp/ks-quarters 1 < /tmp/ks-quarters.grid
/tmp/ks-quarters 2 < /tmp/ks-quarters.grid
```

[The generator](two_quarters.py) also checks the scalar inequalities
in exact rational arithmetic. [The local checker](two_quarters.cpp)
uses the same scale Q = 2²⁷ and angular pitch π/(4·2048) as
[negative.cpp](negative.cpp). All the turn and triangle formulas
are unchanged. There are three cases.

**One mark in each quarter.** Bound the left side of (4) directly
by a, including both triangular subtractions and the turn as in
057za §5. For Φₓ use a separate grid of 1024 intervals per quarter.
For each first-quarter azimuth i store its probability and
seven coordinates of V(W)−V(W₀) for that quarter, from the gap
table of [six.py](six.py). Add the entries for i and j, rotating
the second vector by π/2. This negates precisely modes 2 and 6.
Take the norm of the sum.

The mass uses six signed gaps and each vector coordinate at most
eight. Thus 30(6+8√7) units of 10⁻⁹ cover gap errors. The interpolation
argument of 057za §4 applies separately to the two marks before
using convexity of the norm, costing at most 2·5000 more units.
Adding 12000 units covers all these errors. The integer square
root is rounded up. Store maxima over dyadic boxes of azimuths.

For folded angles α,β at x, the two possibilities up to symmetry
have marks at α and π/2+β or at α and π−β. The turn uses
|sin(α−β)| or cos(α+β) respectively. Use the corresponding
two-quarter table entry with each turn. The separate quarter
bounds give Φₓ−31100 ≤ 1586, allowing an early exit with the
looser bound 1800.

**Three marks using both quarters.** The same check as 057za §5
gives Sₓ ≤ 33460 in both rows. Use Φₓ ≤ 16343+18527 = 34870.

**Remaining cases.** Use the quarter gap sum, omitting turns and
triangular subtractions. Round all marks of a quarter to adjacent
grid points with one uniform variable, preserving order and means.
Each gap then rounds to adjacent points as well. Round opposite
angles independently. For M use the same second derivative
correction as in 057za, added once to the largest grid price at
each fixed mark. For each gap, |f″| ≤ 1/(2π), so interpolation
costs at most one unit of 1/Q by the variance bound and the
pitch squared times Q being below 20. The checker allows two
units per mark and two per quarter. Maximising the rounded sum
by the gap recurrence gives these upper bounds on Sₓ.

| m | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1st row | 14647 | 19898 | 24630 | 39796 | 44528 | 49259 | 53890 | 58522 | 63153 | 67785 |
| 2nd row | 14655 | 19965 | 24767 | 39930 | 44732 | 49534 | 54248 | 58961 | 63675 | 68388 |

For m = 1, 4, 5 and ≥ 6 use Φₓ ≤ 24250, 37175, 39359 and
41664 respectively by §1. For the one-quarter cases at m = 2,3
even 41664 suffices. These give (4). In the tail from six marks
onward the next mark costs at most 4802, below b−1600.

The two-mark checks visit 145103831 and 445863339 boxes.
The three-mark checks visit 4497403 and 4214251 boxes with
804781291 and 766436925 side intervals respectively.
