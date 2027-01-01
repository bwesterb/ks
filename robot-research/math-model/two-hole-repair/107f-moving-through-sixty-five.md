# Moving a hole through 65 perpendicular pairs

Use the graph of all perpendicular pairs of n distinct real rays in
dimension three. Assume flatness, so every ray belongs to one or two
geometric bases. A KS colouring is an independent selection meeting
every basis. A proper labelling uses three labels, with perpendicular
rays different.

A **move** at a hole x takes the label of one of its neighbours y
and makes y a hole instead. All other labels stay unchanged. It is
legal exactly when y is the unique labelled neighbour of x with
that label.

**Theorem, using computer-assisted integrals.** Suppose the family
is KS uncolourable. There is a proper labelling off two holes
admitting a move if

* n = 29 with at most **65** perpendicular pairs, or
* n = 30 with at most **64** perpendicular pairs.

With one fewer pair the initial proper labelling can be obtained by
erasure alone in a single frame of strict dominance. In either
version the move may use a different label from the hole's original
label in the frame. [107b](107b-moving-a-hole-by-averaging.md)
keeps the original label too, through 62 and 61 pairs respectively.

This is a necessary condition. It leaves open how to repair the
holes, and the 29-ray case still allows up to 72 pairs.

## 1. Counting only at potential immobile holes

Use the frame and score of
[062d §1](../frame-cover/062d-two-holes-through-twenty-nine.md).
Assign the label of the largest absolute coordinate. Of the two
ends of each equal-label conflict erase the one with larger score.
Write

    Cᵥ = number of conflicts that erase v,
    Hᵥ = [Cᵥ > 0],       H = Σ Hᵥ.

The erasures here all use the original labels. Let D be the set
of rays of degree at least six. Write H′ for the remaining number
of holes after the operations of [107e](107e-seventy-two-pairs.md).
We may alternatively use no operations and take H′ = H.

**Claim.** If the theorem's move is impossible, every generic frame
satisfies

    H′ + Σ_{v outside D} Hᵥ + Σ_{v in D} Cᵥ ≥ 6.                 (1)

Indeed H′ ≥ 2 since a single hole loses at most two labels on
bases, leaving a class meeting every basis. The last two sums
dominate H, so it remains to consider H′ = 2. At each remaining
hole every label appears on a labelled neighbour, since otherwise
one could fill it and leave just one hole. If no move is possible
every label appears at least twice. Thus both holes are in D.

At each hole demand two incidences with labelled neighbours carrying
the hole's **original** label. This makes four demands in total.

* Each neighbour never erased gives a distinct erasing conflict
  counted in the hole's Cᵥ. A conflict with smaller score at the
  hole would have erased that neighbour.
* Each neighbour put back by 107e can supply at most one demand
  across both holes. In all three operations the label it takes
  occurs among its original neighbours at most once. Charge one
  unit at this neighbour itself, using Hᵥ or Cᵥ as appropriate.

Thus the last two sums supply four, as required. The argument
works equally with D replaced by any set containing every hole of
every immobile two-hole labelling under consideration.

## 2. The short bound without operations

Use **millionths** and take

    q = 25093.855,     a = 48044.674420,     b = 54845.757597,
    B(d) = (6−d)a+(d−4)b.

By [107b §1](107b-moving-a-hole-by-averaging.md) each conflict is
charged symmetrically to its two ends, so E Cᵥ ≤ d q at degree d.
The bound E Hᵥ ≤ B(d) holds at every covered ray by
[062e](../frame-cover/062e-prescribing-a-hole.md).

With H′ = H the contribution at v to the expectation in (1)
is bounded by

    min(B(d),dq) + { min(B(d),dq)    if d ≤ 5
                   { dq              if d ≥ 6.

An upper line on all integer d ≥ 2 is

    4a + (d−4)(b+3q−2a).

Check directly through six. Above six the line's slope exceeds
b−a+q. Summing gives at most **5981637.917804** for (n,m) = (29,64)
and **5969588.772942** for (30,63), where m counts pairs. Both
contradict (1).

## 3. Including the operations

Use (1) with all three operations of 107e. Write h for the size
of D, p for the number of degree-five rays, k = h+p, and

    X = Σ_{d≥6} (d−6),     d₀ = Σ_{d≤4} (4−d),
    p + 2h + X − d₀ = 2m−4n,     L = 2na+(2m−4n)(b−a).

We need the bound of 107e on H′ with a larger saving at small
degrees. Use its notation for slots and halves. A one-gap half
saves 16155 from the allowance before the price deductions.
As in 107e §8, it therefore contributes at least

    16155 − 4·850 − 1000 = 11755

after all deductions including the two half-slots. At degree
three the other half has two gaps and contributes at least
−2000 by the nonnegative two-gap table and the bound of 1000
per slot. Thus at degree three the local saving after the
slot deductions is at least 9755, and at degree two at least
23510. In 107e §1 this permits **6000** in place of 2000 as
the multiplier of 4−d, retaining the separate 2000 bonus for
a one-gap half.

For the cut in 107e §2 use just the absence of four-cycles.
For a set of j rays among k rays define

    U(j,k) = min_{i=1,2,3} floor((binom(j,2)+k binom(i+1,2))/i).

At most U(j,k) incidences lead from the j rays into the k rays,
counting an internal edge of the j twice. Indeed the k counts
of neighbours among the j rays have sum of second binomial
coefficients at most binom(j,2). Use i t ≤ binom(t,2)+binom(i+1,2).
Take

    M = max(0, 4p + 6h + X − U(k,k)),
    Z = max(0, 6h + X − U(h,k)).

The same count as 107e §2 now gives

    E H′ ≤ L − 1473(n−k) − 1817p − 639h − 6000d₀ − 107M − 534Z.

For the other terms in (1) use

    Σ_{v outside D} E Hᵥ ≤ L − 2bh − (b−a)X − 16150d₀,
    Σ_{v in D} E Cᵥ      ≤ (6h+X)q.

The first line uses the one-gap saving at each degree below four,
counting it twice at degree two.

Maximise the sum of the three upper bounds over the integer counts,
with 0 ≤ d₀ ≤ 2(n−k), 0 ≤ X ≤ (n−7)h. These are the maxima over
the full indicated ranges of m.

| n | m at maximum | h | p | d₀ | X | M | Z | Maximum |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 65 | 7 | 0 | 0 | 0 | 21 | 21 | 5999373.865318 |
| 30 | 64 | 4 | 0 | 0 | 0 | 15 | 15 | 5987195.720456 |

This contradicts (1) also at the two new pair counts.

## 4. Controls

Use the order-29 and order-30 rows of [107](107-two-orders-on-each-class.md).
Retain flat abstract KS graphs of minimum degree at least three.
Search for a move over **all** proper two-hole labellings, preferring
moves along an edge of a basis, called a mate move.

| n | No two-hole labelling | Some labelling, no move | Move only on extra edges | Mate move |
|---:|---:|---:|---:|---:|
| 29 | 4 | 0 | 2 | 233 |
| 30 | 94 | 2 | 0 | 2179 |

The two rows with labellings but no move both have fourteen bases.
Their pair counts are 66 and 69. Thus the abstract obstruction
to moving is real even among these small examples. These rows
are controls for necessary geometric tests. Neither sample is
a complete enumeration of possible KS systems.

For the arithmetic and graph tests run

    python3 -B move.py

The [driver](move.py) uses integers in trillionths for the
expectations. [move.cpp](move.cpp) reuses the C++20 parser
and labelling search from 107. The integral bounds are those
already checked in 107b and 107e.
