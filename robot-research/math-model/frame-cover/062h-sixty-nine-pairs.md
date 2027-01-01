# Two holes with 69 perpendicular pairs

**Theorem, using computer-assisted integrals.** Let 30 distinct
real rays in dimension three each belong to an orthogonal triple
of the set. If there are at most **69 perpendicular pairs**, then
after deleting at most two rays the graph of all perpendicular
pairs is properly three-colourable.

This improves the 68 in [062e](062e-prescribing-a-hole.md) by
one. There is no condition on the angular gaps. In particular
a covered obstruction at order 30 has **70 to 75 edges**, using
[104d](../projective-incidences/104d-seventy-five-on-thirty.md).
The two-hole conclusion alone does not give a KS colouring.

At 69 edges the first mean in 062e is 3.005100 or less. We
reduce it to **2.999859963** by counting restorations on *all*
edges and applying the edge bound a second time to the rays of
degree at least five. This forces enough edges between rays
with different numbers of neighbours in their quarter circles.
In contrast to the near-equal spacing test of
[052k](../odd-holes/052k-pentagons-near-equal-gaps.md), the argument
below only needs the sizes of these groups of neighbours in
the final count.

## 1. The first mean and the exceptional ray

It suffices to treat exactly 69 edges by 062e. Use
[062d §§1 and 3](062d-two-holes-through-twenty-nine.md).
In a uniform random frame label each ray by its largest
absolute coordinate and give it score equal to the sum of
the other absolute coordinates divided by the largest.
Erase it if a perpendicular neighbour with this label has
a smaller score. Ignore ties of probability zero.

All probability and expectation bounds in the proof are in
**millionths**. Fix an arbitrary basis through each ray x.
The two mates divide the projective circle of neighbours in
x⊥ into two halves of length 90°. The erasure cost is at most
the sum of the concave upper bound U of 062d on the gaps.
With G(k) = k U(90°/k), each half containing k gaps costs
at most G(k). Use as allowance the line on G(2),G(3), with
their upper roundings from 062e. The total allowance is

    60 G(2) + 18 (G(3)−G(2)) ≤ 3005099.962386.

Here the sum of all 60 half counts is twice the edge count.
We shall save at least 5240. A half with one gap or at least
five already suffices. For five gaps check directly, then use
concavity of G. Each half with four gaps saves at least 3776.
Hence we can assume there is at most one such half, which
makes its ray exceptional with degree e = 6 or 7. Use e = 0
if there is no exception. Only use edges with both ends
nonexceptional for restorations.

For the other rays use the following terms **by count**.
A long gap is one of two gaps in a half, and a short gap is
one of three in a half. For any gap t in those halves write
S(t) for the value of the tangent to U at 45° or 30°
respectively, minus U(t). Any supporting tangent suffices.
In a given half these slacks sum to the saving from unequal
gaps, since the linear terms cancel.

## 2. A lower bound on each three-gap half

A slot at x is the position on its circle of a neighbour y.
Its number s(x,y) is the count of adjacent long gaps. These
are the possible lists, in circular order.

| Degree | Numbers |
|---:|---|
| 4 | 2, 2, 2, 2 |
| 5 | 1, 2, 1, 0, 0 |
| 6 | 0, 0, 0, 0, 0, 0 |

For a slot at the exceptional ray set its number to zero.

**Claim.** On each nonexceptional three-gap half with consecutive
slots at y occupied by x₀,x₁,x₂,x₃, put

    (a,b,c,d) = (s(x₀,y), s(x₁,y), s(x₂,y), s(x₃,y)).

Notice that the numbers are read at the **other ends** of
the four edges. The following savings can be taken simultaneously
over all these halves, on top of the four-gap saving.

    276(b+c) + max(138(a+d), l(a)+l(d)),                           (1)
    l(0) = −70,      l(1) = 205,       l(2) = 345.

### Restorations

A conflict is a perpendicular pair with the same tentative
label. Restore every erased x having just one conflict, with
y, when y was also erased. Then y had at least two conflicts
and stays erased, so all these restorations work together.

For each ordered edge xy compare each long gap A adjacent
to y at x with each short gap B adjacent to x at y. Use the
restoration event of 062d §3 with gaps A and B. It requires
only perpendicularity of x,y, so it applies also to edges
outside the bases. At x the full arc of conflict neighbours
extends from y by less than A on the chosen side and less than
10° on the other. Thus for this comparison we require the
**other gap next to y** at x to be at least 10°. At y
the neighbour across B beats y, who beats x. As in 062d,
comparisons for restoring the same x are disjoint, and the
probability of this one is bounded below by the table for
F(A,B), including the factor 1/4 there.

A long gap is used at most four times, once for each endpoint
and each choice of a gap at the opposite slot. Thus for every
comparison we may include a quarter of its long gap's slack.
Use a lower bound v(B) in [0,280] on

    F(A,B) + S(A)/4,          uniformly for A ≥ 10°.                (2)

The explicit values by sixteenths of a degree are generated by
[extra_pairs.py](extra_pairs.py). Beyond 60° in A use monotonicity
of the event in A. Beyond 60° in B use zero.

### Summing at the short gaps

For the three short gaps t₁,t₂,t₃ of the claim the available
amount, temporarily ignoring the 10° issue, is at least

    Σ S(tᵢ) + (a+b)v(t₁) + (b+c)v(t₂) + (c+d)v(t₃).              (3)

Indeed, at the two ends of each short gap we get a comparison
for every long gap opposite it. After subtracting 276(b+c)
the checker gives these lower bounds for (3).

| Ends a,d up to reversal | 00 | 01 | 02 | 11 | 12 | 22 |
|---|---:|---:|---:|---:|---:|---:|
| Lower bound | 0 | 175 | 277 | 420 | 556 | 714 |

These prove (1). For fixed gaps the left side to check is
affine in b,c, so only 0 and 2 are needed for them.
The three gaps total 90°. The lower indices of their
sixteenth-degree bins therefore sum to 1438, 1439 or 1440.
The slack lower bound on a bin uses its end nearest tangency
and a secant at the tangency point as in 062d §4.

### Very small gaps

A long gap below 10° already saves over 5240, by the costs
at 10° and 80°. So do two short gaps below 10° in one half,
using 10°,10°,70°. In each case concavity justifies taking
the small gaps at their upper limit.

A comparison can now fail the 10° requirement only at a
degree-five ray x, when a long gap and a short gap below 10°
meet at a slot. At most one such slot occurs at x. It loses
at most two comparisons, worth at most 2·280 in (3) at other
rays. But the short half at x has slack at least 2530 by
10°,40°,40°. This covers both its own entire (1), at most
2·345 + 4·276, and those two losses. This proves the claim
even with all such corrections made at once.

## 3. Counting slots across the cut

Let p,h count nonexceptional rays of degrees five and six.
Then p+2h is 18 minus e−4 if there is an exception, and 18
otherwise. At degree five take the l terms of (1). At degree
six take the 138 terms. Consequently

* A slot numbered zero on a nonexceptional ray earns 276 times
  the opposite number. It is internal to a three-gap half or
  is an end of two such halves.
* A slot numbered one earns l of the opposite number. Count it
  for 205. If opposite a nonexceptional zero, use the 276 there
  to bring −70 up to at least 205. If opposite a two, gain a
  further 140. Only an exceptional neighbour may cost us up
  to 276 of the 205 allowance.
* A slot numbered zero opposite a two earns 552, still available
  in full since we have used only zeros facing ones so far.

There are 2p slots numbered one. At most min(e,p) of them
face the exception by simplicity.

Let k = p+h+[e ≠ 0]. The induced graph on these k rays has
at most

    U₀(k) = floor((11k² + 469k − 250)/312)

edges. Indeed k ≥ 8 here. Use [104d](../projective-incidences/104d-seventy-five-on-thirty.md)
with the correction at degree d bounded below by 12(5−d)
for d ≥ 3. A vertex of degree at most two can be deleted
for induction, since 22k+458 ≥ 624 from eight on. At seven
use the elementary path bound 4m ≤ 7(1+√25).

From the p+h nonexceptional rays inside this set to degree
four there are at least 5p+6h−2U₀(k) edges. At most p use
a slot numbered two at the inside end. Thus at least

    M = max(0, 4p+6h−2U₀(k))

earn at least 140 more each. Of these at least (M−2p)₊ earn
552 in place of that 140. Including the exceptional ray,
the saving is at least

    410p + 140M + 412(M−2p)₊ + 3776[e ≠ 0] − 276 min(e,p).

Minimising over the possible h gives 5240, 5980, 5834 for
e = 0,6,7. This proves the bound. The mean is strictly less
than three holes and the number of holes is integral.

## 4. Checking

Run the following from this folder, with Python assertions and
a C++20 compiler supporting signed 128-bit integers.

~~~bash
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
python3 -B extra_pairs.py
~~~

The script uses the two original integrals from 062d. The
discrete part uses only integer arithmetic. The smallest
saving in §3 occurs at p = 8, h = 5, with no exception.
