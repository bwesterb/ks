# Which pentagons cycle the axes?

Use the **short** turns of [060](060-frame-rings.md), choosing a
matching independently on each tied link, the same in both directions.
For five distinct rays with consecutive perpendicularities, the five
edge frames cycle the three axes exactly when at each pivot the
incoming neighbour goes to the slot **other** than the outgoing
neighbour. This is possible precisely when the five diagonal squared
cosines are at most 1/2. If all five are strictly smaller the cycling
is forced.

There is very little freedom in the turning cost of such a pentagon.
Its total absolute turn L and its pentagon loss D satisfy the sharp
bounds

    120° + 2 asin(1/√3) ≤ L ≤ 5 asin((√5−1)/2),
    1/12 ≤ D ≤ 2 − 5(3−√5)/2.

In degrees the first interval runs from 190.5287… to 190.8635… .
In particular the general [180° bound](060b-half-turn.md) can be
improved by more than ten degrees here. The lower endpoints occur
together, and so do the upper endpoints.

## 1. The two maps

Write rᵢ for unit representatives in cyclic order modulo five and
put xᵢ = (rᵢ₋₁·rᵢ₊₁)², D = 2 − Σ xᵢ. Use the order
(previous ray, current ray, third slot) in an incoming frame. In
the outgoing frame the order is (current ray, next ray, third slot).
The current ray stays fixed geometrically. In the indicated slot
numbers, the two possible maps are

* A, a transposition swapping slots 1 and 2, sending the previous ray
  to the next ray,
* B, a three-cycle 1 → 3 → 2 → 1, sending the previous ray to the
  remaining slot.

The short turn gives A when xᵢ > 1/2 and B when xᵢ < 1/2.
At equality either may be used. From
[005](../pentagon-cuts/005-pentagon-convex-hull.md),

    xᵢ = (1−xᵢ₋₂)(1−xᵢ₊₂),      0 < xᵢ < 1.

Thus xᵢ + xᵢ₊₂ < 1. There are at most two A's, adjacent around the
cycle if there are two. One makes the permutation odd, two cancel
and leave B³ = 1. Only the all-B word cycles the axes.

## 2. Sharp lengths and losses

Restrict to all xᵢ ≤ 1/2 and put f(x) = asin √x. The B turn has
absolute length f(xᵢ). Each xᵢ is at least 1/4 by the recurrence.
Fix t=x₀ and put a=1−x₂, b=1−x₃. Directly from that recurrence,

    ab = t,        x₁ = (b−t)/(1−t),    x₄ = (a−t)/(1−t),
    1/2 ≤ a,b ≤ (1+t)/2.

Conversely all such data give real pentagons by 005. The two quantities
at fixed t are

    L = f(t) + g(a) + g(b),     g(a) = f(1−a) + f((a−t)/(1−t)),
    D = t(1+t−a−b)/(1−t).

Both strictly decrease as a,b spread apart at fixed product. For D
this is immediate. For L put A=√(1−a), B=√(1−b), temporarily reusing
the map letters. The derivative of g with t fixed satisfies

    a g′(a) = √a (1−B)/(2 A B),
    a g′(a) / (b g′(b)) = √(b/a) (1+A)/(1+B) < 1    for a>b.

The derivative of the sum with respect to log a, keeping ab=t,
is therefore negative.

At a maximum a=b, since replacing a,b by their geometric mean is
allowed. By rotating the labels this requires every xᵢ equal. The
recurrence gives xᵢ=(3−√5)/2. At a minimum some xᵢ is 1/2, since
otherwise the two parameters can be spread a little. Rotate to
t=1/2. The most unequal parameters are now a=3/4, b=2/3 up to
interchange. The five values form
the multiset {1/2,1/2,1/3,1/3,1/4}.
Substitution gives both bounds.

## 3. Exact checks and a limit on the inference

Run `python3 -B pentagons.py` here. The calculation uses integer
polynomials at √2 or ∛2 with exact sign tests. A bit belongs to a
tied **link** between frames, so all pentagons using the same link
have to respect the same choice. A relevant bit occurs on at least
one pentagon for which cycling is possible.

| System | All pentagons | Forced | Possible with 1 tie | Possible with 2 ties | Relevant bits | Cycling for every assignment, counted after the choice |
|---|---:|---:|---:|---:|---:|---:|
| Conway–Kochen 31 | 70 | 6 | 0 | 12 | 3 | 9 |
| Peres 33 | 72 | 0 | 0 | 36 | 9 | 9 |
| [Cubic 39](../base-types/056c-a-rigid-cubic-example.md) | 93 | 9 | 12 | 0 | 6 | 15 |

For example, Peres has **no individually forced** cycling pentagon,
yet every one of the 512 assignments cycles exactly nine pentagons.
This distinguishes a family of rings whose obstructions cover the
tie choices from one ring that works universally. In general the
question of avoiding all cycling pentagons is a 2-SAT problem.
Each possible pentagon forbids one assignment on at most two bits.

[060](060-frame-rings.md) allows a longer ring. We have no implication
from that theorem alone to the existence of a cycling pentagon. Also
the occurrence of one cannot certify a KS system, as the five pivot
rays alone already show.
