# Forcing a one takes at least 23 real rays

**Theorem, computer-assisted.** On at most 22 real rays in dimension
three, every specified ray can be assigned zero in some colouring.
Use at most one 1 per orthogonal pair and exactly one per base.

This independently verifies the lower bound reported in
[round 26](../../notebook/26-what-a-base-does.md) and the
[write-up](../../writeup/README.md#smaller-results). We use
[037](037-horizontal-choice.md) to reduce most of the problem to
a graph on at most 15 vertices with a matching of forbidden pairs.
There is just one failing graph with its matching in the last search,
and its required extension is impossible in space.

## The mates of a forced one

Impose all geometric constraints. A colouring exists on at most 22
rays, since otherwise [030c](../active-extension/030c-eighteen-nonorthogonal.md)
bounds every degree by three, and so every base is disjoint from all
others. There are then at most seven bases, which are colourable by
[025b](../cap-cover/025b-seven-cannot-cover.md).

Suppose the theorem fails and take a smallest example, with u forced
to one. Every neighbour of u has degree at most three by 037.
There are r ≥ 1 bases through u, since otherwise one could simply
set u to zero. Write their other members as aᵢ,bᵢ and remove u
and all 2r mates to leave a set R of at most 21 − 2r rays.

Each mate has at most one extra neighbour. It is in R, since two
different mates perpendicular to one another in the plane of the
mates already form a base with u. No two mates have the same extra
neighbour, since their common perpendicular is u. No mate is in a
second base.

Now colour R. To extend with u = 0 we must be able to choose aᵢ or bᵢ
for each i. The only obstructions are indices where **both** have an
extra neighbour and both neighbours are selected. Thus it suffices to
forbid selecting both ends of each of at most r disjoint pairs in R.
These pairs impose no requirement of a one, even if they happen to
form a triangle with another edge.

## At most two bases through u

With just one obstructing pair, at least one of its endpoints can be
assigned zero by minimality. With no pairs there is no obstruction.

For r = 2 and two pairs, take one endpoint of each. We can assign
both zero in R. Indeed |R| ≤ 17. Try selecting their common
perpendicular v, adjoining it if necessary and keeping the original
bases of R. At most 15 rays of R are active at v. If this fails,
the remaining contexts are a contradiction as in
[028](../active-rays/028-fifteen-active-rays.md). This needs all
15 active rays. But in the unique equality case of
[028b](../active-audit/028b-context-search-and-rigidity.md)
the four mandatory pair contexts have four different horizontal
completions. R has room for only two horizontal rays, and a pair
context in this problem can come only from an original base whose
horizontal completion is in R.

## At least three bases through u

Here |R| ≤ 15. Discard any vertices of R outside all its triangles,
assigning them zero. On the remaining m vertices we need an
independent set hitting every triangle and avoiding both ends
together of every pair in a matching of size at most

    r ≤ floor((21 − m)/2).

If m = 0 the empty set works. Otherwise enumerate all graphs of
minimum degree two without a four-cycle. This includes every possible
remaining graph because any two rays have just one common perpendicular.
Keep those covered by their triangles.

At a search node take any independent transversal avoiding the
matching already chosen. To break it one of the still available pairs
must lie entirely in that transversal and use free endpoints. Branch
on each such pair, stopping if there is no budget left. Whenever no
transversal exists, adjoin u and two fresh mates per chosen pair,
with their required contacts to its endpoints. This is a subgraph
of any actual counterexample following that branch. A refutation
therefore covers all ways of completing the partial matching.

The search [matching.cpp](matching.cpp) gives the following counts.
There are no graphs at order four. A failure is counted before the
geometric test.

| m | graphs | covered | nodes | failures |
|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 1 | 0 |
| 5 | 2 | 1 | 2 | 0 |
| 6 | 4 | 2 | 4 | 0 |
| 7 | 10 | 2 | 13 | 0 |
| 8 | 30 | 4 | 27 | 0 |
| 9 | 116 | 11 | 169 | 0 |
| 10 | 546 | 26 | 1,101 | 0 |
| 11 | 3,162 | 69 | 5,261 | 0 |
| 12 | 22,849 | 263 | 47,254 | 0 |
| 13 | 200,139 | 1,279 | 490,209 | 0 |
| 14 | 2,094,034 | 7,176 | 2,440,985 | 0 |
| 15 | 25,782,334 | 54,227 | 30,295,201 | 1 |

In graph6 and zero-based vertex labels the failure is

    N?BDA_gECUQaKWWcHc?    0-2  5-8  11-12

The [squared-cosine test](../squared_intervals.hpp) at depth eight
refutes the extended graph on 22 vertices. This proves the theorem.

## Reproduction

After verifying the dependencies of 037, use nauty geng and a C++20
compiler, with assertions enabled. From this directory in Bash run

    set -o pipefail
    g++ -std=c++20 -O3 -march=native matching.cpp -o /tmp/ks-matching
    (for n in {3..15}; do geng -qfd2 "$n" || exit; done) | /tmp/ks-matching

Here f excludes four-cycles and d2 requires minimum degree two.
The enumeration relies on geng covering these isomorphism classes.
The order of labels can change the number of search nodes. The
checker requires a geometric refutation of **every** failed branch.
The last case alone can be checked by piping the graph6 token above
to the executable.
