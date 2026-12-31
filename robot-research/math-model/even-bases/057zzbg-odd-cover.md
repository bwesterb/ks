# An odd cover by colourings on eighteen rays

**Theorem, computer-assisted.** On at most eighteen distinct
real rays in dimension three, an odd number of KS colourings
can be chosen so that **each ray is selected an odd number
of times**. With every ray covered by a basis, five
colourings suffice and this is sharp.

Equivalently the all-ones vector belongs to the binary affine
hull of the vectors of selected rays. This also applies
when not all geometric constraints are required.

**Consequence.** On any specified subset H of the rays,
some colouring selects a number congruent to |H| modulo two.
Indeed, summing over the odd cover gives this parity in
total. Thus any parity identity common to all colourings
holds at the formal all-ones assignment. For example any
four marks can receive even total weight, and any three
marks can receive odd total weight.

## Proof

First take the part covered by geometric bases. If it has
a proper three-colouring, its three colour classes give
three KS colourings selecting each ray exactly once. Two
copies of any one class can be appended.

For every covered exception use the classifications of
[073](../three-colours/073-seventeen-to-need-four.md)
and [073c](../three-colours/073c-eighteen-covered-rays.md).
On seventeen rays try all 81 choices of completing the
four body diagonals in 073. On eighteen rays use all 77
graphs surviving the first tests in 073c, including graphs
subsequently excluded.

The [check](odd_cover.py) lists independent selections
meeting every basis. Store all pairwise binary sums of
distinct selections. In each case two stored sums differ
by the complement of a selection. This is a five-colouring
odd cover.

Now extend each colouring by zero on every uncovered ray.
For each such ray x add a colouring selecting x, available
by [051e](../connectivity/051e-integer-forced-zero.md),
and a copy with x switched off. Their sum changes only
the x coordinate. This proves the assertion without the
coverage assumption.

On a covered set an odd cover by three colourings would
give a proper three-colouring. The three selection counts
at a basis are positive odd integers summing to three,
so each is one. The exceptions in 073 show sharpness.

Similarly, with five colourings the counts at each basis
are 3,1,1. The rays selected three times therefore give
a KS colouring themselves, since two triples of indices
among five cannot be disjoint.

To reproduce the finite check run `python3 -B odd_cover.py`
in this directory with assertions enabled.
