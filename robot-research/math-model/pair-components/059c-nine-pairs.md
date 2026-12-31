# Nine outside pairs force a colouring

**Theorem, computer-assisted.** Let X be a ray-critical KS system
of at most thirty real rays in dimension three. Impose all
perpendicularities and all geometric bases. Take any subset meeting
every basis. Add each ray of X with two neighbours already in the
set, continuing as long as possible. Either the set generates
everything, or at least **twenty rays** are left out and they
form a single connected component.

In particular on 29 rays **any ten rays that meet all bases**
determine the whole system by common perpendiculars. On 30 rays
eleven suffice. If the rays defined over a subfield K of the
reals meet every basis, then either **all rays are defined over
K or at most n−20 are**. As in [059](059-seven-pairs.md), the
coordinate assertion holds for any positive definite metric
over K in the chosen coordinates. A ray defined over K needs one
nonzero representative over K.

## 1. The outside graph

By [059b](059b-eight-pairs.md) we need only exclude exactly
eighteen outside rays. Write R for the induced graph on the
generated set and G for the induced graph outside. Every outside
ray has exactly one neighbour in R. Indeed it is in a basis by
criticality, and the basis meets R, but two neighbours would bring
it into R. Thus it lies in just one basis. This gives a perfect
matching of nine pairs in G. The third ray in a basis at one
of the pairs is called its normal.

The graph G has no triangle or square and has minimum degree
at least two. The last condition holds because every ray needs
degree at least three in X. At degree two a ray in a basis
could be restored by looking at its two mates.

Any colouring of R extends if the outside pairs whose normals
are unselected have independent representatives. No further
restrictions between the two graphs arise. Each ray in R can be
selected individually in a colouring of R by
[051e](../connectivity/051e-integer-forced-zero.md), since there
are at most twelve rays there. Thus G has independence number
at most seven. Eight independent rays would hit eight distinct
pairs, and after selecting the ninth normal in R we could use
the necessary part of the eight.

Generate G as in 059b, bounding independence by seven throughout.
Add a vertex of minimum degree, excluding a triangle or square
and testing for seven independent old non-neighbours. At orders
through sixteen it is enough to use new degrees through three.
At seventeen and eighteen use degrees through four. Indeed a
minimum degree d would need at least 1+d² vertices by taking
two steps from any vertex. Only at the last order require
minimum degree two. The generation leaves **4,844,120** graphs.

## 2. Selecting several normals at once

Try every perfect matching. Partition its nine pairs according
to equality of their normals. Call the distinct normals terminals.
Two different pairs on one normal cannot have adjacent endpoints
or endpoints with a common neighbour in G, as in 059b.

Call a set of terminals successful when the outside pairs **away
from** these terminals have independent representatives. This is
upward closed. For each matching compute all subsets of the pairs
that can be represented, then look up success by omitting the pairs
on the selected terminals. Reject a partition if any single
terminal is successful.

As in 059b make two graphs on the terminals.

* An edge of C records an outside edge between the classes.
  Its two terminals cannot be perpendicular, by the square rule.
* An edge of L is an edge of C whose two terminals together are
  successful. The two terminals must be nonadjacent in R and
  cannot both be selected in a colouring of R.

The new issue is that L can be **empty** even when C has many
edges. In particular it would be unsafe to demand a large pattern
of pairwise implications. We use simultaneous selection of three
or more terminals both to prune the placements and in a final
check. We also obtain an upper bound of four on the size of L
from the R side of the calculation in §3.

| Objects | Number with repetitions after generating G |
|---|---:|
| Perfect matchings | 122,847,522 |
| Partitions passing the initial tests | 569,943,328 |
| Of these, L with zero edges | 4,465 |
| One edge | 45,273 |
| Two edges | 333,796 |
| Three edges | 1,700,050 |
| Four edges | 6,684,936 |

## 3. Small supports in R

Let H be the graph induced by the vertices in bases of R. At
least two bases are required there by
[036](../frame-average/036-ten-bases-always-colour.md). All
vertices of R outside H must be terminals, since they are in a
basis of X. The generation of
[051g](../connectivity/051g-low-degree-mates.md) gives 379
triangle-covered graphs without squares through order twelve.
Keep those having at least two bases and permitting each vertex
to be selected. As in 059b list every colouring of H.

An old vertex, in H, has the record of colourings selecting it.
For a new terminal outside H, specify its neighbourhood D in H.
Members of D are at pairwise distance at least three. Record all
colourings of H avoiding D. Only nonempty records are needed.
Two new terminals can have the same description but may share
at most one neighbour. A nonadjacent pair with intersecting
records can be selected together by taking a common colouring of
H, selecting any new terminals of that pair, and setting other
new terminals to zero.

First append to H only the new terminals used by edges of L.
Try multisets of descriptions as in 059b §3. Every new terminal
here needs at least one potential partner with disjoint record
and no known adjacency. Take the graph of all such pairs on
old and new vertices. Keep only supports with no isolated new
terminal in this graph. If L is empty the support is just H.

Use the sign test of 059b §4 on this partial graph. It expands
an inner product in a basis and tests only the identities with
one or two nonzero terms. This is safe even though edges between
new terminals have not been decided. The only possible bases
are in H. In an expansion involving two new terminals, each can
be perpendicular to at most one member of the basis. Counting
their own inner product as nonzero, a test with at most two
terms therefore requires them to be perpendicular to different
members. Their own inner product is then necessarily nonzero by
the square rule.

There are **378** choices of H and **1,315** supports passing
these tests. In all of them the possible pairs with disjoint
records number **at most four**. The program checks this bound
independently of the partitions. Since L must inject into this
graph, no partition with more than four edges of L is needed.

## 4. Fitting the terminals

Place the nonisolated terminals of L injectively in the support,
using all its new vertices. Require each edge of L to use a
possible pair. Then place the isolated terminals of L on unused
vertices of H or append new vertices with their descriptions.
Stop at twelve vertices in R. When placing a terminal require
all C pairs to be nonadjacent. Any successful pair with
intersecting records needs an edge in R, which we can insert
immediately between two new terminals. Forbid any new triangle
or square in R.

The program uses these further reductions.

* Generate up to 64 automorphisms of H. They act on descriptions
  by permuting D. Initially keep only permutations fixing each
  preliminary description. Require them to fix every previous
  placement as well. If a candidate image is smaller in the
  fixed order under any remaining permutation, omit it. A least
  representative of any valid placement survives. Exhausting the
  group is unnecessary.
* After placing the nonisolated terminals of L check the rays
  of H that still have degree two and are not terminals. Each
  needs either to become a terminal or to occur in a later D.
  Use the minimum number of sets covering these rays, allowing
  singletons and all possible D. Compute it recursively by trying
  each set covering the first uncovered ray. If R is full only
  singletons are possible.
* For zero, one or two edges of L, precompute inclusion-minimal
  successful sets of at least three terminals. Upon placing the
  last member of such a set, intersect all its records. If
  nonempty, we would have a colouring unless at least one pair
  of new members is adjacent or can still be made adjacent.
  This tests all pairs that are outside C and can be joined
  without making a triangle or square.

## 5. Completing the graphs

After a placement, first take all still possible edges in R at
once, even if mutually incompatible. If an independent selection
in this supergraph meets the original bases and selects a
successful set of terminals, every completion permits a colouring.
Next insert G and all links to its normals. Try every subset of
the remaining possible edges between new terminals. Reject an
insertion causing a triangle on a new edge or a square. Check
minimum degree three in X.

For each completion test again for a colouring. In both tests
loop over the colourings of H, checking extensions on the other
vertices of R. It suffices to try maximal independent extensions,
since success is upward closed. In particular a remaining vertex
already compatible with the selection and with no remaining
neighbour can always be taken. For the other choices branch on
inclusion. Test the set of selected terminals by the lookup of
§2.

There are **3,290,326** placements before these last checks.
The following exclusions count with multiplicity. First use the
same two-term sign equations as in §3, now on the whole graph.
Then use the [squared-cosine interval test](../squared_intervals.hpp)
at depth one on the remaining 48. This test needs only the
necessary conditions of [028](../active-rays/028-fifteen-active-rays.md).

| Order | Candidates | Sign refutations | Interval refutations |
|---:|---:|---:|---:|
| 27 | 86 | 86 | 0 |
| 28 | 3,258 | 3,258 | 0 |
| 29 | 36,306 | 36,306 | 0 |
| 30 | 804,702 | 804,654 | 48 |
| Total | 844,352 | 844,304 | 48 |

Thus no placement works. This calculation needs no lower bound
on KS order and no classification of eighteen active rays.

## Reproduction

Run in this directory with Python assertions and a C++20 compiler.

    python3 -B nine.py

The script builds the independent-set generator using the same
source as [eight.py](eight.py) with the order and independence
bound increased. It runs the graph join of [eight.cpp](eight.cpp)
with KS_NINE defined on batches of 80,000 outside graphs. The
interval stage uses [filter.cpp](../active-extension/filter.cpp).
All totals above are checked. The outside generator took about
twenty CPU minutes and the join about forty-five on the test
machine. The optional switches let one supply a previously
generated graph6 file or save per-batch logs and sign survivors.
The default command regenerates everything.
