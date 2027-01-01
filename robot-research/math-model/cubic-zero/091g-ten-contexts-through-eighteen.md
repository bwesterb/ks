# The only ten-context obstruction through eighteen active rays

Fix a real ray X in dimension three. Let A be a finite set of
distinct rays nonorthogonal to X, excluding X itself. Call them
active. Require an independent transversal of these contexts.

* Every orthogonal triple of active rays.
* Any specified collection of orthogonal pairs of active rays
  whose planes contain X.

Independence excludes selecting any two perpendicular rays.

**Theorem, computer-assisted.** With at most ten contexts and
at most eighteen active rays, the only obstruction, up to
orthogonal transformations and relabelling, is the one in
[091](091-ten-bases-forcing-zero.md). It has eighteen active
rays, six triples and four specified pairs.

This removes the limit on the number of specified pairs in
[091c](091c-ten-contexts-and-four-pairs.md). Its separate result
for at most two specified pairs on nineteen active rays still applies.

**Corollaries.** For a family of N real rays impose all
geometric bases and perpendicular pairs. Suppose X belongs
to the family and at most ten bases miss X.

1. If X cannot be selected, at most N−19 rays are perpendicular
   to X. Equality requires the four distinct horizontal normals
   of 091 and all ten bases away from X. Thus through 23 rays,
   a forced zero with at least four neighbours gives exactly
   091, with equality at N = 23. In particular X belongs to
   no geometric basis in that case.
2. In a KS family at most **N−20** rays are perpendicular to X,
   without an order restriction. In particular if X occurs in
   r bases then N ≥ 20+2r. If at most two of the bases away
   from X meet X⊥, the stronger N ≥ 21+2r follows from 091c.

Indeed, giving X one leaves precisely such a problem on A.
Each basis missing X contains at most one neighbour of X,
whose deletion leaves a pair with plane containing X. In
the equality case each such pair needs its normal present.
By 091 §4 adding X and any further rays in X⊥ to the example
still allows a colouring.

## 1. Minimal requirements

Use 091c §1. Minimise the active set retaining all surviving
contexts, then the specified pair requirements, then the
perpendicularities outside the retained contexts. Removing any
active vertex, with its contexts, or dropping one pair
requirement now permits a transversal. Every vertex is covered.
Let T count retained contexts and k the specified pairs.
Complete each pair by its normal, which lies in X⊥. Distinct
pairs can have the same normal.

At most seventeen active rays are excluded by the proof of
[091e](091e-eighteen-active-rays.md). In its only ten-context
candidate the extra forced basis (4,9,14) consists solely of
active rays. It would already be among the retained triples.
For eighteen active rays and k ≤ 4 we have 091c. Its only
obstruction already uses the full allowance of vertices and
contexts, so none could have been dropped at these two steps.

At least nine contexts remain by
[027c](../zero-arcs/027c-nine-required.md). Nine need at least
three full triples by
[056am](../base-types/056am-two-full-triples.md), and ten need
at least two by
[056ai](../base-types/056ai-ten-binary-pairs.md). This leaves

    T =  9,  k = 5,6
    T = 10,  k = 5,6,7,8.

## 2. Two local bounds

Write r(v) for the number of retained contexts through an
active ray v. Two active rays in the same context are mates.
Call retained perpendicularities outside the contexts extra.
Use

    K(v) = Σ_mates u (r(u)−1) + Σ_extra neighbours u r(u).

The frame bounds of
[056bz §2](../base-types/056bz-nine-on-twenty-two.md) give

    r(v) + K(v) ≤ T−2,
    K(v) + K(w) ≤ T−1       for each extra vw.

Here we count active neighbours only. To check the assumptions,
let L(v) be the contexts through v or containing one of these
retained neighbours. Each context away from v contains at most
one such neighbour, by uniqueness of the common perpendicular.
Thus |L(v)| = r(v)+K(v). The quadrant argument about v with
X selected meets every listed basis touching v or one of its
actual perpendicular neighbours and one further basis of choice.
This gives the first inequality.

For an extra vw, the intersection of L(v) and L(w) consists
precisely of the contexts through v or w. Another intersection
would produce a square or a common active perpendicular, which
would put vw in a retained triple. The frame with axes v,w
and their common perpendicular is **not listed**. Its third
axis may coincide with a horizontal normal used elsewhere.
Choose signs putting X in its closed positive octant and select
every nonaxis ray there as in 056bz. This meets every listed
basis touching a coordinate plane, in particular the union of
L(v) and L(w). The union has size K(v)+K(w), giving the second
inequality.

### A second frame cannot match all three partners

Suppose an active triple has all three slots in specified pairs.
No other active triple has a matching of three perpendicularities
to the corresponding three partners.

Indeed use the first triple as coordinate axes scaled to give
X = (1,1,1), with positive diagonal metric (a,b,c). Its partners,
given by perpendicular projection of X, are

    A = (0,1,1),     B = (1,0,1),     C = (1,1,0).

Let the second triple consist of p,q,r perpendicular to A,B,C
respectively. Resolve B·C in this triple. Since B·q = C·r = 0
and bp₂+cp₃ = 0, we obtain

    a ‖p‖² = (B·p)(C·p) = a²p₁² − b²p₂².

Hence p is the first axis. Cycling gives back the first triple,
as claimed.

## 3. Cover search

Use [028b](../active-audit/028b-context-search-and-rigidity.md)
with the [row operations](../base-types/watch.hpp) of 056bz §3.
On the eighteen active vertices, the k specified pairs form a
matching by uniqueness of projection. No such pair occurs in
an active triple. Grow all T−k active triangles starting from
the matching, insisting on pairwise distances at least four
before each addition. Group by bare adjacency matrices as in
028b and require every vertex covered. Each independent
transversal of the contexts in this graph gives a row requiring
an extra edge among its vertices.

Add extra edges, creating no triangle or square, and enforce
the acyclic order of 028b on paired endpoints. For the bounds
of §2 start with mate costs and add r(w) to K(v) and r(v) to
K(w) on choosing vw. Test the changed vertex bounds and every
affected edge bound. All costs are nonnegative.

Use two further necessary conditions to supply auxiliary rows.

* Every specified pair, every triple with a vertex occurring
  just once, and every context when T = 9 is necessary. For
  triples this follows from vertex deletion or 027c. At any
  vertex v of such a context F there must be a repeated mate
  outside F or an extra edge. Indeed take a selection after
  omitting F. It misses F. If no such neighbour exists,
  select v and erase any selected mates, whose sole contexts
  are now met by v. This gives a contradiction. When an extra
  edge is necessary, reserve at least one unit of K(v) in the
  initial bound and require some incident extra in the search.
* At T = 9 use [056ae](../base-types/056ae-blockers-on-both-sides.md).
  At most two pairs can have an endpoint with fewer than
  two distinct active blockers. For each endpoint an upper
  bound on blockers is the number of repeated mates outside
  the pair plus the number of extra neighbours. Include
  available extra edges to find pairs already forced below
  the threshold. If two such pairs exist, require at least
  two possible blockers at every endpoint of all other pairs,
  branching on incident extras until this count is reached.

Branch on a shortest unmet row. Only genuine transversal rows
can witness necessity of chosen extra edges. As in
[091f §3](091f-three-horizontal-neighbours.md) the row helper
has room for all possible extra edges. At covers check deletion
of each vertex and omission of each pair, then the matching
test of §2.

## 4. Geometry

Introduce one formal normal per pair and join each to X.
Apply [path signs](pole_signs.py) as in
[057zzaj §1](../path-signs/057zzaj-signs-and-rank.md),
orienting each active ray towards X. Thus scalar products
between X and active rays have positive sign. A wedge of
two formal normals at X could degenerate. Use a three-edge
walk involving such a wedge only if the endpoint neighbourhoods
of the two corresponding pairs intersect at an active ray.
This forces the normals distinct by uniqueness of the
common perpendicular.

Group survivors by relabelled active adjacency matrices,
permuting pairs, swapping endpoints and sorting the remaining
vertices. The cache compares all 153 upper triangle bits.
Ties, collisions in sorting keys and cache evictions can only
repeat work.

For the interval test adapt
[056bc](../base-types/056bc-active-supports.md) to T contexts
and up to 27 vertices. Use supports of size at most eight in
exactly the same way, enlarging the mask table to 2ᵀ entries.
The active independent sets are computed on retained edges,
as allowed by 056bc §1. With the resulting initial height
intervals apply its squared-cosine test to depth eight, keeping
all inconclusive cases. Coincident formal normals are allowed.

For those left, run [squared_intervals.hpp](../squared_intervals.hpp)
directly at depth 34 on the same augmented graph. Compare the
last survivors by isomorphisms fixing X, hence preserving the
normal vertices and the matching.

## 5. The remaining graph

The only survivor has pairs 01, 23, 45, 67, 89. These strings
use single digits. The other contexts and edges are

    triples     (0,2,10)   (1,4,11)   (3,13,14)
                (5,10,12)   (15,16,17)
    extra       (1,6)   (2,8)   (3,15)   (4,9)   (5,16)
                (6,8)   (7,12)   (7,13)   (9,14)   (11,17).

Its constraints on 0 through 14 and X include **every equation**
used in 091e §2. Thus once more (4,9,14) must be an active
triple, contradicting the list. This resolves the last case.

## 6. Reproduction

Use [ten_pole.py](ten_pole.py), which adds
[these filters](active_filters.hpp) to a temporary copy of the
028b program. Run with assertions enabled and a C++20 compiler.

    python3 -B ten_pole.py

Separate runs may specify T followed by one or more k values.
The first table counts bare graphs, search nodes, minimal
covers and survivors of all vertex and pair deletion tests.

| T | k | Bare | Nodes | Covers | Deletions |
|---:|---:|---:|---:|---:|---:|
| 9 | 5 | 78 | 262,524,977 | 4,437,676 | 4,178,008 |
| 9 | 6 | 18 | 116,236,381 | 894,729 | 874,623 |
| 10 | 5 | 1,884 | 596,717,267 | 27,826,888 | 23,361,151 |
| 10 | 6 | 316 | 389,923,539 | 11,872,707 | 9,811,695 |
| 10 | 7 | 47 | 72,996,095 | 1,039,610 | 862,209 |
| 10 | 8 | 7 | 4,329,124 | 11,525 | 10,156 |

The last stages count survivors of the frame matching and
path-sign tests, then trials after grouping and survivors
of the two interval tests in succession.

| T | k | Matching | Signs | Trials | Depth 8 | Depth 34 |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 5 | 4,167,148 | 3,409,131 | 1,876,493 | 0 | 0 |
| 9 | 6 | 872,786 | 813,078 | 480,314 | 0 | 0 |
| 10 | 5 | 22,938,079 | 13,714,183 | 10,352,593 | 2 | 1 |
| 10 | 6 | 9,595,140 | 7,739,189 | 5,296,820 | 3 | 0 |
| 10 | 7 | 843,166 | 749,611 | 476,045 | 0 | 0 |
| 10 | 8 | 9,992 | 8,875 | 4,643 | 0 | 0 |
