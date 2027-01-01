# Two prescribed zeros on 21 rays at ten geometric bases

**Theorem, computer-assisted.** On at most 21 real rays in
dimension three with at most ten geometric bases, any two
specified rays can simultaneously be given zero. A colouring
meets every basis and never selects two perpendicular rays.

**Sharp consequence.** Suppose a ray X is present and at most
ten geometric bases miss it. Then forcing X to be zero costs
**at least 23 rays**, including X. This holds regardless of
the number of bases containing X. The construction of
[091](091-ten-bases-forcing-zero.md) attains 23.

Indeed, suppose there are at most 22 rays. At three or more
neighbours of X use [091f](091f-three-horizontal-neighbours.md).
At degree two, delete X, apply the theorem to its neighbours
and restore X at one. At degree one or zero use
[037b](../prescribed/037b-forced-one.md) on the remainder.
Consequently on at most 21 rays with at most ten geometric
bases **every ray in any prescribed plane can be set to zero
simultaneously**. Adjoin the normal if necessary and select
it. This too is sharp, by deleting X in 091.

Here is one consequence for counting mates. In a KS family
of N rays suppose r bases contain X and exactly ten miss X.
Call a mate of X shared if it occurs in a second basis. Let
H count the shared mates. The ten bases away from X cover at
most N−1−2r+H rays. Within that union one cannot set the
whole plane X⊥ to zero, since otherwise one could add X at
one and restore the remaining rays at zero. Thus

    H ≥ 23 + 2r − N.

At fourteen bases and r = 4, this requires at least one
shared mate on 30 rays and two on 29. At fifteen bases and
r = 5, at least three are required on 30 rays.

## 1. Reduction to nineteen variables

Write A,B for the two marks and X for the common perpendicular.
If X is present, select X by
[056bl](../base-types/056bl-forced-zero.md). Otherwise each
basis contains at most one mark. At most eight bases are
settled by [027c](../zero-arcs/027c-nine-required.md), applied
after adjoining X with no new basis requirements. At nine
bases apply [056bz](../base-types/056bz-nine-on-twenty-two.md)
to their union, restoring all uncovered rays at zero. Thus
there are ten geometric bases. By
[056bi](../base-types/056bi-two-zero-cost.md) the two zeros are
possible on at most twenty rays even with any ten **listed**
bases. Hence every one of the nineteen unmarked rays is
necessary in a counterexample.

Set A,B to zero. Retain every triple of unmarked rays as a
context that has to be met. A basis through a mark gives a
pair that has to be met, with the mark as its label. Each of
its endpoints is nonorthogonal to X, since otherwise the
partner would be X. The pairs form a matching. Indeed given
one endpoint u, the partner is the projection of X onto u⊥.
Unmarked rays outside the matching may lie in X⊥.

Thin the required pairs until every one is necessary. Then
thin the perpendicularities among unmarked rays outside the
retained contexts to a minimal set still preventing a solution.
The following facts hold.

* Each variable is still necessary, by the twenty-ray result
  applied after deleting it. Thus each lies in a context.
* Both labels occur, by 037b on the remaining rays if one
  mark has no further requirement. Nine or ten contexts remain
  by 027c, since it permits arbitrary lists.
* Each paired endpoint has at least two unmarked neighbours.
  Otherwise on omitting the pair, if it is missed, choose the
  endpoint with only its partner as a neighbour.
* The neighbourhoods of all paired endpoints of one label
  are disjoint among the variables. Their only possible common
  neighbour is that label. Therefore each label occurs at most
  four times, since five pairs would cost at least twenty
  distinct neighbours. The total number k of pairs is 2 to 8.

## 2. A local requirement for all slots of a necessary context

Call a variable shared if it occurs in at least two retained
contexts. A context C containing an unshared variable is
necessary. Delete that variable, colour, then put it back at
zero. This meets every other context. Every pair context is
also necessary by construction.

For **each** slot y of a necessary context C at least one of
the following holds.

* In a different context, y has a mate which is shared.
* The variable y has a perpendicular neighbour via an edge
  outside the retained contexts.

Indeed take a selection meeting all contexts except C. It
must miss C entirely. If both alternatives fail, deselect
the other slots in all other contexts of y and select y.
The deselected slots occur nowhere else, so all contexts
are now met. This explains the extra rows in the search
below. No assumption that every triple is necessary is used.

## 3. Finite check

Use [028b](../active-audit/028b-context-search-and-rigidity.md)
to enumerate a matching and all remaining triples on nineteen
vertices. As there, a cycle of arrows on paired endpoints
is impossible. For i with partner i′, every other paired
neighbour of i′ has strictly smaller squared X-height than i
by projection. This uses only the paired endpoints.

Assign the k pairs to two nonempty groups up to exchanging
the marks, using the disjointness and degree sums of §1 as
in 056bi. Upon selecting an extra edge, exclude all other
edges that would give a vertex two neighbours from the same
group of endpoints. At each step sum the current endpoint
degrees in each group, counting at least two per endpoint.
A sum over nineteen is impossible. At equality the endpoints
already at degree two or higher cannot take further edges.

As in 028b, every independent transversal of the bare
contexts gives a row requiring an extra edge. Add the rows
of §2 when the first alternative there fails. Branch on
an unmet row with fewest available edges. Only an original
transversal row can witness necessity of a selected edge.
The symmetry check on the extra edges may ignore the two
groups. Among relabellings preserving the bare contexts
take a largest extra-edge string. Its transported assignment
is one of the groupings tried, up to exchanging A,B.

When all rows are met, test all variable deletions and
individual pair omissions. Adjoin A,B with their incidences
to the endpoints, and X perpendicular to both. The
[squared-cosine test](../squared_intervals.hpp) at depth
two excludes every remaining graph. Its cache uses full
adjacencies with a temporary loop marking X, removed before
the test. Clearing the cache merely permits repeated tests.

## 4. Replay

Run [two_labels.py](two_labels.py) with
[two_labels.inc](two_labels.inc), standard Python and a
C++20 compiler, with assertions enabled.

    python3 -B two_labels.py

Optional arguments are the desired values of k. Bare graphs
are counted before partitioning. Covers count minimal edge
covers surviving the branch tests, with their groupings.
The next column keeps covers passing the omission tests.
The last two count interval calls after caching and survivors.

| k | Bare graphs | Nodes | Covers | Omissions | Calls | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 23,705 | 70,752,706 | 1,166,555 | 1,161,887 | 571,229 | 0 |
| 3 | 11,693 | 471,864,744 | 11,249,046 | 11,109,141 | 4,726,237 | 0 |
| 4 | 3,063 | 549,024,333 | 16,547,813 | 16,277,480 | 6,077,296 | 0 |
| 5 | 662 | 220,061,837 | 4,616,484 | 4,559,833 | 1,300,868 | 0 |
| 6 | 137 | 29,965,144 | 305,388 | 299,441 | 73,726 | 0 |
| 7 | 29 | 388,790 | 10,394 | 10,394 | 1,306 | 0 |
| 8 | 6 | 17,767 | 258 | 258 | 41 | 0 |
