# The pentagon hull strengthens the linear test on whole graphs

**Result.** Three square-free graphs admit exact rational squared-cosine
tables for the [round 39](../../notebook/39-rings-of-five.md) rules, even
with the four-in-a-row lower bound and every one-diagonal bound from
[001](../pentagon-loss/001-pentagon-loss.md). Each becomes infeasible
after imposing just two or three linear inequalities from
[005](../pentagon-cuts/005-pentagon-convex-hull.md), with an integer
certificate. These are tests of embeddability. All three graphs have
0/1 colourings, so there is no advance here on the minimum KS order.

Run `python3 check.py` from this folder. It uses only standard Python
and the tangent formula in [hull.py](../pentagon-cuts/hull.py). The
checker verifies the old feasible points and the new contradictions,
and reruns the colouring checks.

## Examples

The graphs come from [round 38](../../experiments/interval-test/README.md)
by deleting edges. Line numbers start at one and vertices at zero.
Each certificate embeds its own original graph6 and list of deletions.

| certificate | input file and line | deleted edges | rays | bases | pentagons | new rows used | contradiction |
|---|---|---|---:|---:|---:|---:|---|
| angle-38 | angle-passes.g6, 38 | (9,14), (0,2) | 29 | 16 | 12 | 2 | 0 ≤ −1614 |
| order28-09 | order28-linear.g6, 9 | (6,17), (5,6) | 28 | 15 | 11 | 3 | 0 ≤ −8336 |
| order28-33 | order28-linear.g6, 33 | (18,24), (25,26), (4,13) | 28 | 14 | 15 | 2 | 0 ≤ −45 |

Angle-38 has minimum degree three and every ray lies in a base. Its old
solution assigns zero to some nonedges and attains S=2 on some rings.
The two order-28 examples have minimum degree two. Their old solutions
are **strictly** between zero and one on all nonedges and have S<2 on
every pentagon. Thus simply insisting on these strict inequalities
does not explain the extra exclusions.

## What was checked

The variables are the off-diagonal entries c(i,j), indexed by
j(j−1)/2+i for i<j. Entries are symmetric, with unit diagonal.
For the old feasible points we check these constraints.

* Entries lie in [0,1] and vanish on the edges.
* Each row sums to one on a base, and to at most one on an edge.
* Along a path p,a,b,q of four distinct rays,
  c(p,b)+c(p,q)+c(a,q) ≥ 1.
* On every ring, S is the sum of its five squared diagonal cosines xᵢ.
  We check D = 2−S ≥ 0 and D ≤ H(xᵢ) for every i. This includes the
  lower bound S ≥ (15−5√5)/2. The check uses xᵢ ≥ D and
  (xᵢ−D)² ≥ xᵢ(xᵢ+D)² to avoid radicals.

For the contradiction the available rows are the elementary constraints,
the path inequality, S ≤ 2 and the tangents in 005 at the four pairs
(1,1), (2,2), (1,3), (3,1) for each of five indices. Each certificate
lists signed integer multipliers keyed by zero-based row number
in the deterministic `rows` generator. The checker allows negative
multipliers only for equations and verifies that all variables cancel
with a negative right-hand side. It does not need the H inequalities
in this direction.

## Discovery

I sampled deletions from the saved graphs, screened out 3-colourable
graphs, and compared the two linear programmes. SciPy HiGHS found
the approximate feasible points and dual solutions. I added violated
tangents to H, then solved the active equalities by rational elimination
and rounded the free coordinates. For the two strict examples I also
asked for a small positive margin on nonedges and on 2−S. The final
integer checks are independent of floating point. This was a targeted
search for witnesses, with no estimate of typical speed or exclusion rate.
