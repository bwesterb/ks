# More expensive repairs at repeated horizontal labels

Use the setting of [056by6](056by6-common-azimuths.md).
There are nine listed real bases in dimension three with
a prescribed pole. Removing horizontal labels leaves
binary pairs and full contexts. A repair is available at
a pair on a given side if one of its two endpoints lacks
blockers on that side. Count one repair per pair per side.

**Theorem, computer-assisted.** Suppose selection fails.
For any f available repairs, 0 ≤ f ≤ 2, the number m of
retained active contacts satisfies the following lower
bounds. As in 056by6, one may use formal slots and count
slot contacts instead when that problem is impossible.

| Label multiplicities | f = 0 | f = 1 | f = 2 |
|---|---:|---:|---:|
| 3 | 16 | 26 | 38 |
| 3+1 | 13 | 22 | 33 |
| 2+2 | 9 | 20 | 33 |
| 3+1+1 | 10 | 19 | 29 |
| 2+2+1 | 6 | 17 | 29 |
| 2+2+2 | 9 | 20 | 32 |
| 3+2 | 16 | 26 | 38 |
| 3+2+1 | 13 | 22 | 32 |

The last two rows concern formal variants or intermediate
bounds. [056by4](056by4-five-pairs-on-two-labels.md)
and [056by5](056by5-another-label.md) have stronger
exclusions with the indicated labels.

### Consequences

* At **3+1** there is at most one repair. Indeed the five
  full bases give at most ten contacts among themselves
  and twenty with the four pairs. The single pair gives
  at most two with the other three by uniqueness of the
  common perpendicular.
* At **2+2+2** there is at most one repair. Two groups of
  two allow at most three contacts between them by the
  forest argument of [056by §1](056by-six-pairs-in-two-planes.md).
  Thus m ≤ 3+18+9 = 30.
* At **2+2** two repairs require equality in m ≤ 10+20+3.
  This is impossible for geometric bases by §2 below.
* At **3+1+1** in [056bp8](056bp8-threefold-label-cost.md)
  with a full basis meeting the neighbourhood of the
  threefold label, there is at most one repair, even with
  more than twenty active rays. The bound there gives m ≤ 27.

In each case with at most one repair, at most one pair
can be deficient and even there one side has blockers
at both endpoints.

## 1. Two new arc tables

Use the proof of 056by6 §§2–3 unchanged with the
[two-pair table](gaps_pair.txt) and the
[threefold table](gaps_three.txt). Both have 48
subintervals and nondecreasing widths. The simultaneous
loss on one side at a given label with t unmarked
gaps there is at most G(t). With b binary pairs and
t counted separately on each side at each label,

    2 m C ≥ 2(P−(9−b)(P−L)) − Σ G(t).

Here G(0) = 0. The remaining integers are as follows.

| Quantity | Two-pair table | Threefold table |
|---|---:|---:|
| P | 100,000,000,013 | 100,000,000,014 |
| L | 89,043,002,193 | 89,269,162,477 |
| C | 321,410,584 | 414,222,605 |
| G(1) | 12,769,936,511 | 11,965,201,762 |
| G(2) | 22,114,727,854 | 21,497,477,080 |
| G(3) | 29,913,602,542 | 29,239,758,200 |

Run the [checker](gap_weights.py) here with assertions
enabled. It calls the integer verifiers of
[027b](../zero-arcs/027b-eight-contexts.md) and 056by6.
For each placement of f marks take the better bound and
then minimize over placements. The arc tables themselves
are certificates, so no numerical optimizer is required.

    python3 -B gap_weights.py

For the construction, scale the total weight to one.
Optimize the two expressions

    5L − G(2) − G(1) − 33C,
    4L − G(2) − 2G(1) − 27C.

These target repairs on opposite sides at one label or
on different labels with the same remaining gap counts.
Use the knot constraints on widths and contact bounds
of 027b, imposing monotonicity on each row. For G(1)
use a variable for the maximum loss on each cell with
the two endpoint inequalities of 056by6. For G(2)
use every pair of cells. To linearize the overlap credit
H(i,j), sum just the affine terms positive at the
earlier 056by6 widths. This underestimates the credit
for all solutions. Add constraints at intermediate
points of the contact edges by testing the interpolated
bounds and inserting the supporting affine expressions
where they fail. Finally round to integer weights at
scale 10¹¹, take prefix maxima and raise the contact
bounds until the continuous integer checks pass.

## 2. Equality at two pairs through each label

For this step assume the nine are all the geometric
bases. One may also use the formal variant of giving
the two labels zero while retaining all other slots.
Failure in that variant implies failure with their
common normal selected. In particular the common normal
cannot occur among the nine bases by
[027c](../zero-arcs/027c-nine-required.md).

Suppose two repairs are available. At m = 33 all possible
contacts between full bases and pairs are present, as are
all ten contacts among full bases and three between pairs.
In particular the bases are disjoint except for the given
labels. No three slots across disjoint bases can form a
geometric basis as they would have to repeat. Every
contact is necessary since thinning preserves the two
repairs and a thinned obstruction would still need 33.

Use [056by8 §2](056by8-threefold-and-another-ray.md)
with two pairs at each label. The same four exponents
suffice, with ordered exponents within each group. They
are scaled to integers in [0,18] and identified under
simultaneous reversal. Of 38 comparison tables only one
has three cross contacts. Its code is 1031, with digit
conventions of 056by4 §5. For each of the five other
bases we need a row hitting all four pairs.

The [short check](complete_pairs.cpp) calls the
[row generator](four_pair_orders.hpp) of 056by8. The
tests apply to a single row. In particular a slot hitting
two leaves cannot hit a cross contact at both ends since
that gives a geometric basis. Each hit must have a witness
against the three cross contacts. At either label a
quarter turn advances two positions. Run

    g++ -std=c++17 -O3 complete_pairs.cpp -o /tmp/complete-pairs
    /tmp/complete-pairs

The output is `1031 130 0`. Of the 130 possible rows
**none** hits all four pairs. Thus the required equality
cannot occur.
