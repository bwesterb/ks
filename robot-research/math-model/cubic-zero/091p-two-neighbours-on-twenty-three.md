# Two perpendicular neighbours on 23 rays

**Theorem, computer-assisted.** Let X be one of at most 23
distinct real rays in dimension three. If X has at most two
perpendicular neighbours and at most ten geometric bases
miss X, there is a colouring selecting X. Impose all
perpendicular pairs and geometric bases.

Equivalently, on at most 22 rays with at most ten geometric
bases **two rays alone in their plane may both be assigned
zero**. Indeed, if the normal X is absent, adjoin it and
apply the theorem. If present, use
[091d](091d-two-zeros-at-ten-bases.md). In the other direction
delete X and set its neighbours to zero before restoring it.
For zero or one neighbour use
[037b](../prescribed/037b-forced-one.md).

## 1. Reduction

Use 091d up to 22 rays including X. Thus suppose a
counterexample has 23 rays, two neighbours A,B of X and
twenty active rays, meaning those distinct from X and
nonorthogonal to X. Every active triangle gives a required
triple. A basis missing X and containing A or B gives a
required pair among the active rays. Call A or B its label.
A basis with both would contain X.

A colouring selecting X amounts to an independent transversal
of all these contexts. Retain all active triples. Drop pair
requirements until each remaining one is necessary for the
contradiction. Then drop perpendicularities among active rays
outside the retained contexts until those retained are also
necessary. As in 091d, we have the following facts.

* Deleting any one active ray and all its incident
  requirements permits a solution, by 091d. Hence all
  twenty active rays are covered.
* Both labels still occur. Otherwise apply 037b to the
  twenty rays with just one label adjoined and prescribe
  that label at zero.
* There are nine or ten retained contexts by
  [027c](../zero-arcs/027c-nine-required.md), which permits
  arbitrary lists. There are at least two active triples by
  [056ai](../base-types/056ai-ten-binary-pairs.md).
  Thus the retained pair count k lies between two and
  eight. In fact k ≤ 6 by
  [091l](091l-two-stars-and-three-bases.md). We have checked
  the two larger values too.

## 2. Search

Apply the two-label search of 091d with twenty active rays.
The paired endpoints form a matching. A pair has no common
active neighbour. Two different endpoints with the same
label cannot have a common active neighbour either, since
the label itself is their common perpendicular. Thus the
active neighbourhoods of endpoints with a given label are
disjoint. Each endpoint has at least two active neighbours
by necessity of its pair. The active degrees at each label,
counting at least two per endpoint, must therefore sum to
at most twenty. We try all nonempty bipartitions of the
pairs up to exchanging the two labels.

Use the active vertex and extra edge inequalities of
[091g §2](091g-ten-contexts-through-eighteen.md), which
do not assume any bound on the number of active rays.
Use its §3 auxiliary rows for necessary contexts and for
deficient pairs when there are nine retained contexts.
The three-partner matching test is unnecessary here.
For symmetry maximise the extra-edge string over
relabellings of the bare graph, transporting the assignment
of labels along with it. As in 091d the transported
assignment is among the bipartitions tried.

The row routine allows 36 extra edges. Indeed a graph with
no square on twenty vertices has at most 48 edges by
summing binomial(degree,2) and using convexity. At nine
contexts k ≤ 7 even by the weaker bound above, giving at
least 27−2·7 = 13 initial edges. Ten contexts give at least
30−2·8 = 14.

At each minimal cover passing the vertex deletion and pair
omission tests, introduce the two actual labels and X. Join
each paired endpoint to its label and both labels to X.
The path signs use positivity of the scalar products of
active representatives with X. This is where the assumption
that A,B are the only rays in X⊥ enters. Use the same
support intervals as in [091i](091i-three-pairs-on-nineteen.md)
at depth four. All retained graphs are excluded.

## 3. Replay

Run [twenty_pole.py](twenty_pole.py) in this directory with
standard Python and a C++20 compiler, assertions enabled.
Optional arguments select individual values of k.

    python3 -B twenty_pole.py

The covers are counted before the omission tests. The last
two test counts are after omissions and after path signs,
respectively. Every graph passing signs gets a separate
interval call, with no cache.

| k | Bare graphs | Nodes | Covers | Omissions | Interval calls | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 11,524 | 912,930,134 | 11,798,638 | 11,751,937 | 241,702 | 0 |
| 3 | 4,684 | 3,976,842,545 | 93,301,175 | 92,500,378 | 1,814,321 | 0 |
| 4 | 1,248 | 3,724,813,901 | 111,426,312 | 109,661,088 | 2,885,594 | 0 |
| 5 | 297 | 808,703,214 | 22,845,276 | 22,434,384 | 476,931 | 0 |
| 6 | 74 | 50,185,361 | 1,582,962 | 1,572,381 | 27,847 | 0 |
| 7 | 18 | 1,537,505 | 41,149 | 41,149 | 608 | 0 |
| 8 | 5 | 36,376 | 127 | 127 | 0 | 0 |
