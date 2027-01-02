# Shrinking the space of three poles as bases are imposed

Take a **fixed placement** of distinct real rays and impose all
perpendicular pairs. Vary the list of required geometric bases.
A majority means one vote by three ordinary open 45° caps, as in
[109b](109b-majority-of-ordinary-caps.md).

**Results.** One can keep a finite list of pairs of cap selections,
each with a bit set of possible third caps. For the seven critical
placements below **every colourable sublist** admits a majority.
For the first five an ordinary cap already works on every
colourable sublist. These statements also hold on every subset of
the rays by using just the bases required there and extending by
zeros.

The last example below gives a **34-ray system with a unique
colouring** requiring a majority. Adding one ray gives a **35-ray
system with a unique colouring** for which every majority fails.
A second round suffices.

## 1. The finite search

In the sphere of poles each ray contributes two boundary circles.
An open cell has a constant cap selection. For existence of a
colouring without external prescriptions, keep only the
**inclusion-maximal cap selections**. Each is realised on an
open cell, since a small perturbation preserves every strict hit
and maximality prevents additions. Thus there are O(n²) of them.
Replacing any input by a superset is safe since majority is
monotone and still independent. This reduction can fail if a
zero is prescribed externally and has no blocker among the 1s.

Write M for the number retained. For each unordered pair of
selections A,B, allowing repetition, start with all M possibilities
for C. When a basis is imposed, intersect this bit set with the
following list.

| A and B on this basis | Allowed C |
|---|---|
| Both miss | None |
| Both hit the same ray | Any |
| One hits x and one misses | Those hitting x |
| One hits x, the other y ≠ x | Those hitting x or y |

These are all the cases, since a cap never contains two rays
from a basis. Once single-ray bit sets are stored, one update
uses O(M² ⌈M/w⌉) operations on w-bit words. Store the old bit sets
at a branch if backtracking is needed. The table gives an exact
test of existence of a depth-one colouring. Only emptiness of
each bit set matters, so pairs with no possibilities can be
dropped.

Two limitations matter for enumeration.

* With a fixed placement **adding perpendicular pairs does not
  shrink this search**. Every intermediate selection respects
  them already. In the expensive part of the graph search the
  right angles are being assigned before a placement is known.
  A list of cap masks from one realisation need not apply to a
  different one. A colouring witness is useful for any graph
  whose constraints it meets.
* An empty search is necessary for uncolourability, and by §3
  is insufficient. A positive result always gives a colouring.

## 2. Seven tests

Use all geometric bases in the columns counting pole pairs.
The core size counts individually essential bases. On these seven
inputs the core itself is uncolourable. The column headed
"jointly hit" counts pairs A,B that never both miss a basis.
"Forced fits" counts pairs still possible after *also* imposing on
C all single-ray requirements from bases hit by exactly one of
A,B. In all seven cases imposing the final row of the previous
table leaves no pair. The last column counts **colourable basis
sublists with no cap colouring**. A majority works on all of them.

| System | Bases | Core | M | Pairs | Jointly hit | Forced fits | Need majority |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Conway–Kochen](../../experiments/local-minimality/ck31.txt) | 17 | 17 | 118 | 7,021 | 5,527 | 3,716 | 0 |
| [Peres](../../experiments/local-minimality/peres33.txt) | 16 | 13 | 124 | 7,750 | 6,582 | 4,752 | 0 |
| [Integer 33](../interior/047f-fourteen-interiors.md) | 17 | 17 | 133 | 8,911 | 7,100 | 4,815 | 0 |
| [Integer 34](../interior/047c-thirteen-interiors.md) | 19 | 19 | 157 | 12,403 | 9,189 | 5,808 | 0 |
| [Integer 35](../interior/047f-fourteen-interiors.md) | 19 | 19 | 154 | 11,935 | 9,190 | 6,054 | 0 |
| [Eleven sides, 35](../interior/eleven_side_35.txt) | 20 | 20 | 147 | 10,878 | 8,206 | 5,314 | 1 |
| [Eleven sides, 37](../interior/eleven_side_37.txt) | 21 | 20 | 169 | 14,365 | 10,738 | 6,666 | 8 |

Thus even on these uncolourable examples many pairs survive the
constraints from missing bases. Agreement on bases where the two
caps choose different rays does much of the work.

## 3. One additional ray forces a second round

Number the [37 rays](../interior/eleven_side_37.txt) from zero.
Delete 6, 9 and 14. The resulting 34 rays have 19 geometric
bases. Their unique colouring selects the original indices

    0, 1, 4, 5, 10, 15, 19, 22, 23, 27, 28.

Even omitting the basis 17,24,27 leaves the same unique colouring.
Its sign matrix has three distinct rows up to sign, so it
cannot come from a cap. It is the majority M(A,B,C) with the
following poles. Each entry gives the direction, without
normalisation.

    A = (1, 1, 4)      B = (1, 2, 3)      C = (1,−7, 3)
    D = (1, 0, 2)      E = (2, 1, 3)      F = (3,−2,−1)

Now add z = (5,−1,2). Its only perpendicular neighbours are
8 = (0,2,1) and 24 = (1,1,−2), which are perpendicular and
both coloured zero. The new basis forces z to one. The unique
extended colouring now has **five distinct sign rows up to
sign**. By [109b §4](109b-majority-of-ordinary-caps.md) it is
impossible with a single majority. It is given by

    M( M(A,B,C), M(A,D,E), M(B,E,F) ).

## 4. Replay and exactness

Run the [checker](positions.py) with assertions enabled.

    python3 -B positions.py

The checker enumerates maximal sets avoiding perpendicular pairs
and certified bad triples from 109b. This is initially an upper
bound. Every resulting maximal set has a strict integer pole,
verified by exact comparison in ℤ[√2]. Thus the list is exact
even if a bad triple was overlooked. Floating point is used only
to propose integer poles. To see the search for maximal sets,
add a ray x to the current set, excluding its perpendicular
neighbours and any ray that now completes a bad triple.
Remember excluded siblings still compatible with the current
set and emit a leaf only if none of them can extend it.

For the last column collect the sets of bases missed by each
maximal cap. The sublists having no cap are exactly the hitting
sets of these sets. Subtract the sublists containing the core.
The core is checked by directly enumerating independent choices.
For each core member the bit set test finds a majority when that
member alone is omitted. Thus omitting any one of them suffices,
covering every sublist without a full core. The two examples in
§3 are checked separately by enumeration and by evaluating the
displayed poles.
