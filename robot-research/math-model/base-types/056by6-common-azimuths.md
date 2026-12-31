# Charging a union of gaps at a repeated label

Use nine listed real bases in dimension three with a prescribed
pole X. Remove horizontal labels as in
[056ae](056ae-blockers-on-both-sides.md), forming b binary
pairs and 9−b full bases. Assume there is no selection.
Count m retained contacts as there. One can instead use formal
slots and count contacts between slots of disjoint original
bases if the resulting selection problem is impossible, as in
[056al §3](056al-splitting-repeated-slots.md). Both versions
allow discarding contacts while keeping impossibility.

A pair at a label A can admit a **repair** on either side of
the plane perpendicular to A. This means some one endpoint
lacks blockers on that side, with ray representatives oriented
towards X. Count at most one repair per pair per side.

The new observation is that two pairs at A have gaps measured
from the **same azimuth**. On a given side of the plane the
union of their gaps is shorter than the sum, with a larger
saving at three pairs. This also applies if only some horizontal
labels are removed, the others remaining as eligible variables
as in [056bj §2](056bj-nine-base-cost.md).

## 1. Bounds

**Theorem, computer-assisted.** For any f available repairs,
0 ≤ f ≤ 2, the corresponding column is a lower bound on m.
The first column lists the multiplicities of the removed labels.

| Multiplicities | f = 0 | f = 1 | f = 2 |
|---|---:|---:|---:|
| 3 | 14 | 22 | 30 |
| 3+1 | 12 | 20 | 28 |
| 2+2 | 6 | 17 | 28 |
| 3+1+1 | 10 | 18 | 26 |
| 2+2+1 | 4 | 15 | 26 |
| 3+1+1+1 | 8 | 16 | 25 |
| 2+2+2 | 4 | 15 | 26 |
| 2+2+1+1 | 2 | 14 | 25 |

The bounds complement earlier ones. For instance at 3+1 a
single repair gives 20 in place of 15 from 056ae. At six
pairs the two-repair inequality in
[056by §2](056by-six-pairs-in-two-planes.md) still gives
the stronger uniform 27.

For **3+1**, with three pairs at A and one at B, the
individual costs at f = 2 are as follows.

| Repairs | Lower bound |
|---|---:|
| Both at B | 35 |
| One at each label | 32 |
| Both on the same side at A | 31 |
| Opposite sides at A | 28 |

In fact **only the last row is possible**. Among the five
full bases, those hitting all three pairs at A correspond to
four possible quarter turns by
[056by2 §2](056by2-separated-stars.md). Each can occur at
most once. Thus at most 14 contacts go from these bases to
A pairs, at most five to the B pair, at most ten join full
bases, and at most two join pairs. For the last bound, each
B endpoint can meet at most one A leaf by uniqueness of the
common perpendicular with A. Hence m ≤ 31. Equality requires
four full bases hitting all three A pairs. Their four
quarter turns give blockers on both sides at every A leaf,
so no A repair is possible in that case.

## 2. A union on one side

Use the monotone widths of 056ae §§2–3, including saturation
at the high end of rows with positive activation index.
Lengths below are in units of π, so the circle has length
two. Fix the two antipodal azimuths of the endpoints of
all pairs at one label. In every such pair use the same
one of the two azimuths as start. Let h be the squared
height of its endpoint there.

In a table row of weight p with normalised half-width λ,
the missed interval on either side, measured from the
chosen start towards that side, is

    (λ(h), 1−λ(1−h)).

Use the empty interval when the right end does not exceed
the left. Sort the unmarked pairs on this side by h. Both
ends are nondecreasing. Thus the length of the union is
the sum of lengths minus the overlaps of **consecutive**
intervals. Each new interval can meet the earlier union
only in the immediately preceding interval.

The following numbers bound the row-weighted union lengths
for t unmarked pairs on one side.

| t | G(t) |
|---:|---:|
| 0 | 0 |
| 1 | 11,453,537,554 |
| 2 | 22,195,695,213 |
| 3 | 30,156,400,621 |

To check this, use cells i = 0,…,47 for squared heights
in [i/48,(i+1)/48]. At an internal knot choose the adjacent
cell away from 1/2, either at 1/2. For a row with activation
index e the gap is empty unless e ≤ min(i,47−i). When
eligible both widths are given by their linear pieces.
Indeed the knot convention places any saturation boundary
in an ineligible cell.

Let w(k) be the tabulated width at knot k, including the
weight p. In cell i bound the weighted single loss D(i) by
the maximum over k = i,i+1 of

    Σ rows eligible at i   max(0,p−w(k)−w(48−k)).

This uses convexity on the cell. For consecutive cells i ≤ j
allowing equality, a lower bound H(i,j) on their weighted
overlap is

    Σ rows eligible at both   max(0,p−w(j+1)−w(48−i)).

Here monotonicity allows the latest left end and earliest
right end. Starting with T₁(i) = D(i), use

    Tₜ₊₁(j) = D(j) + max over i ≤ j of (Tₜ(i)−H(i,j)).

The maximum of Tₜ over its final cell gives G(t).

## 3. Combining with repairs

Take the f marked gaps and repair them as in 056ae §3.
For label A of multiplicity r and side s let t(A,s) be
r minus the number of these marks at A on side s. A
necessary inequality is

    2 m C ≥ 2(P−(9−b)(P−L)) − Σ over A,s of G(t(A,s)),

where

    P = 100000000012,   L = 89418754550,   C = 485674784.

Indeed each full miss costs at most P−L, and all ordinary
clashes and clashes with the original selection are paid
at C per contact. The remaining misses cost the union
length on each side divided by two.

There is one potential additional charge, a contact
between two additions. It requires different labels,
since two different pairs through a label have no contact.
Its probability is bounded by the intersection of their
two **opposite**, unrepaired gaps by the reflection
argument of 056ae §3. These belong to different unions in
our sum. Counting those unions separately pays for the
intersection in addition to the union of all misses.
If both repairs are at a single pair the additions are
never simultaneous.

Run the [integer checker](common_gaps.py) in this directory.

    python3 -B common_gaps.py

It rechecks the monotone table and gives all three
columns and the side counts at 3+1 and 2+2.
