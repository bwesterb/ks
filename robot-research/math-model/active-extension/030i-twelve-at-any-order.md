# At nineteen active rays, twelve requirements at any order

**Theorem, computer-assisted.** Let X be any direction and let a
finite uncolourable family of distinct real rays in dimension
three have exactly nineteen active rays, meaning rays outside
both X and X⊥. Take all t active triples. Retain any minimal
list of k orthogonal active pairs spanning X such that
these t+k contexts admit no independent transversal. Then

    5 ≤ k ≤ 7,                   t+k ≥ 12.

There is no bound on the number of horizontal rays. In particular
**if at most eleven geometric bases miss X, at least twenty rays
are active**, at any order. If X is present and N is the number
of rays this gives d(X) ≤ N−21 and 2r(X) ≤ N−21 under the same
hypothesis. Here d counts perpendicular neighbours and r counts
geometric bases at X.

Indeed adjoin X if absent, imposing all geometric bases and pairs.
An independent transversal of the active triples and the pairs
from bases missing X would complete a colouring with X selected
and the horizontals set to zero. Minimise those pairs. The
number of active rays is at least nineteen by
[030e](030e-nineteen-companions.md), and at equality the twelve
required contexts would already need twelve bases missing X.
This removes the order condition and the use of the six-untouched
theorem in [030h](030h-eleven-at-equality.md).

## The two additional rows

Use the proof, notation and
[verifier](above_ten.py) of 030h §2. At t+k = 11 only k = 6
remained. Above eleven we now also exclude k = 4.

| t+k | k | Bare diagrams | Cover nodes | Minimal covers | Passing deletions | Surviving | Grouped | Extension nodes |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 6 | 3,659 | 5,577,725,819 | 203,888,519 | 141,281,185 | 199 | 199 | 5,025 |
| ≥12 | 4 | 4,834,804 | 922,623,865 | 86,972,387 | 59,470,964 | 427 | 426 | 2,664 |

In the first row 198 diagrams close by the simultaneous conflict
test of [030g §3](030g-ten-at-equality.md). For the last diagram,
the [uniform selection test](seventeen.py) at interval depth six
finds one independent selection of active rays meeting all active
triples for which every possible conflict is excluded. Thus this
diagram also permits X at zero regardless of the added horizontals.

In the second row there were 396 survivors with twelve contexts
and 31 with thirteen before grouping. All 426 grouped diagrams
close by simultaneous conflicts. The assertion leaves k = 5,6,7
at twelve or more requirements open.

## Replay

From this directory with Python assertions enabled and a C++20
compiler, run

    TMPDIR="$HOME/tmp" python3 -B above_ten.py 11 6
    TMPDIR="$HOME/tmp" python3 -B above_ten.py 12 4

Supplying `--logs` followed by the corresponding raw classifier
log repeats the grouping and extension steps.
