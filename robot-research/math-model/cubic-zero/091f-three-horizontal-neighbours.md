# Ten geometric bases allow selection at degree three or above through order 22

**Theorem, partly computer-assisted.** Let X be a ray among at
most 22 distinct real rays in dimension three. Impose every
perpendicular pair and geometric basis. If X has at least three
neighbours and at most ten bases miss X, then **X can be
selected**. In particular any forced zero with these neighbour
and basis counts needs at least 23 rays including X, attained
by [091](091-ten-bases-forcing-zero.md).

**Plane version.** On at most 21 rays with at most ten
geometric bases, any plane containing at least three of the rays
can be assigned all zeros. Adjoin its normal if necessary and
select it. In particular an irredundant requirement to hit
three or more coplanar marks, in the sense of
[053](../plane-types/053-coplanar-clauses.md), needs at least
22 rays at this basis count. The four horizontal labels of 091
give equality after deleting X, and all fifteen nonzero words
occur there.

## 1. Reduction to three horizontal labels

Call the neighbours of X horizontal and the other rays besides
X active. Suppose selecting X is impossible. By
[091e](091e-eighteen-active-rays.md) there are at least
eighteen active rays. Consequently the order is exactly 22,
with eighteen active rays and three horizontal rays.
All ten bases away from X must be present. With fewer,
[027c](../zero-arcs/027c-nine-required.md) leaves exactly nine,
excluded by
[056bz](../base-types/056bz-nine-on-twenty-two.md). Indeed
their union has at most 21 rays and carries exactly those
nine geometric bases. Select X with these bases met and
restore every other ray at zero.

Deleting any ray except X permits X at one by
[056bl](../base-types/056bl-forced-zero.md). Thus every ray
other than X lies in a basis away from X. Indeed if it did
not, we could colour after deletion and give it zero. Every
basis through X is already met.

As in 091e the ten bases give k active pairs completed by
horizontal labels, and 10−k active triples. Each of the three
labels occurs. The pairs are a matching, since at an active
endpoint the partner must be the projection of X onto the
perpendicular plane. If k ≤ 4 use [091c](091c-ten-contexts-and-four-pairs.md).
After discarding redundant pair contexts the sole candidate
through eighteen active rays is the graph of 091 omitting
the extra edge (16,21). It needs four distinct labels. Indeed
the endpoint neighbourhoods of every two of its four pairs
intersect, as can be checked in §1 there. If k ≥ 9 there
is at most one full triple, excluded by the hand theorem of
[056ai](../base-types/056ai-ten-binary-pairs.md).

This leaves k = 5,6,7,8.

## 2. A search with all label assignments together

Use the context method of
[028b](../active-audit/028b-context-search-and-rigidity.md).
Here **keep all ten contexts**, including every pair requirement.
Thin only the extra edges among active rays to a minimal set
preserving impossibility. All active vertices are still necessary,
since any vertex deletion worked even with all those extra edges
present. A vertex occurring in just one context needs a retained
extra neighbour. Otherwise colour after deleting it. If its
context is missed, select it. If the context is met, restore
it at zero.

Number active rays from 0, with pairs (2i,2i+1) for
0 ≤ i < k. Start with this matching, then add all 10−k
triangles, insisting that their slots are at pairwise
distance at least four before each addition. The graph is
square-free and every active triangle is included. Discard
uncovered graphs and as in 028b group by relabelled adjacency
matrices. The matching consists exactly of the edges outside
triangles, so these keys retain it.

For the bare graph enumerate all partitions of the k pairs
into three nonempty groups up to permutation, assigning a group
for the first time in order of appearance. The groups represent
different horizontal normals. Keep only partitions with the
following property on the graph of active perpendicularities.

* No active vertex has two different neighbours among endpoints
  of pairs from the same group.

Indeed those two endpoints have their unique common perpendicular
at the corresponding horizontal ray. Use this rule in the same
way as [056bi](../base-types/056bi-two-zero-cost.md), here with
all partitions held in one bitset. Before adding an active edge
ij with j an endpoint, eliminate all partitions giving j the
group of any current endpoint neighbour of i. Apply the same
test at i if appropriate. Only i and j can become new common
neighbours, so this maintains exactly the required partition
set. An empty set ends the branch.

## 3. Extra edges and geometric tests

Use the 028b search on each bare graph. Each independent
transversal gives a row requiring at least one further edge
between two of its members. Choose an unmet row with fewest
available edges and branch on those edges, forbidding each one
in later branches. Include the outstanding private-vertex
requirements of §2 among the row choices. An added edge may
make neither a square nor a triangle. Use the acyclicity
test on paired endpoints of 028b throughout.

For speed reuse the row and symmetry tests of 056bz §3.
Only genuine transversal rows witness necessity of the selected
edges. A cached witness is rechecked when needed. The symmetry
test can ignore the labels because all their partitions are
tried together. The row helper has room for 36 extra edges,
which suffices. Indeed with e edges on eighteen active vertices,
counting length-two paths and applying Cauchy gives

    (2e)²/18 − 2e ≤ 18·17,

so e ≤ 41 and at least k ≥ 5 edges are already present.
When all transversal rows are hit also test that deleting any
active vertex, dropping just its incident contexts, restores
a colouring. No test assumes that omitting an individual
context works.

For each remaining partition, attach the three labels to
their respective endpoints, and X to all three labels. Further
perpendicularities are allowed. Apply the path signs of
[057zzaj §1](../path-signs/057zzaj-signs-and-rank.md) and
the [squared-cosine interval test](../squared_intervals.hpp)
at depth twelve. The path sign test equates determinant
products on three-edge walks and is valid also at degree two.

## 4. Checking

The [driver](three_labels.py) uses the 028b source with
[these additions](three_labels.hpp), the path sign procedure of
[054d](../small-cuts/054d-balanced-three-ray-cuts.md) and the
[056bz row helper](../base-types/watch.hpp). Run with assertions
enabled, using standard Python and a C++20 compiler. No earlier
log is needed for this step.

    python3 -B three_labels.py

The covers column counts minimal transversal covers passing
the branch tests. The next column keeps covers passing vertex
deletion. Assignments then count their possible partitions as
in §2. The last two columns count survivors of each geometric
test in succession.

| k | Bare graphs | Nodes | Covers | Deletions | Assignments | Signs | Intervals |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 1,884 | 238,453,099 | 6,011,865 | 5,759,312 | 8,721,329 | 277,340 | 0 |
| 6 | 316 | 108,261,831 | 1,360,966 | 1,290,092 | 2,227,104 | 97,261 | 0 |
| 7 | 47 | 14,893,149 | 69,583 | 63,374 | 114,596 | 4,755 | 0 |
| 8 | 7 | 741,623 | 455 | 455 | 1,154 | 174 | 0 |
