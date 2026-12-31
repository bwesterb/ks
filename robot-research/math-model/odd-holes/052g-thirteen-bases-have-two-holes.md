# Thirteen bases and two disjoint odd holes

**Theorem, computer-assisted.** Suppose n = 29 or 30 distinct real
rays in dimension three are covered by exactly thirteen orthogonal
triples. Count every perpendicular pair and every orthogonal triple.
If the rays are uncolourable then **some pentagon has a vertex-disjoint
odd hole**. In particular a pentagon exists. Neither criticality nor
flatness is required.

This extends the packing of
[052d](052d-two-holes-from-a-pentagon.md) and
[052e](052e-twelve-bases-force-a-pentagon.md) to another base count.
Below we test whether there could be a system in which **every**
pentagon meets every odd hole. This hypothesis includes the case
of no pentagons. The search uses the projection inequalities of
052d on newly formed pentagons. There is no search for coordinates.
The shorter argument of [052f](052f-thirteen-bases-from-a-pentagon.md)
already handles systems known to have a pentagon. The calculation
here was started before that argument was available and is independent
of its new estimates.

## 1. Generating the bases

By [027c](../zero-arcs/027c-nine-required.md), the multiplicity r
of any ray is at most four. The [generator](bases_thirteen.py) uses
T = 13 vertices to represent the bases. Each shared ray is specified
by the subset of two, three or four vertices containing it.
At most three such subsets can use a vertex. Complete each vertex to
three slots with fresh private rays. We require

    w = Σ_shared (r−1) = 3T−n.

The incidence graph of bases and shared rays has no cycle shorter
than ten. Distinct bases meet at most once. A triangle of bases with
three distinct crossings would force the same orthogonal triple at
all three bases. A quadrangle of bases would give two common
perpendiculars to two different rays.

Here are full generation details. Use the auxiliary graph on
bases joining any two that share a ray. Its maximal cliques of
size at least two recover precisely the shared subsets. Indeed
any three pairwise intersecting bases have a common ray by the
triangle argument. A connected component can be enlarged by one
unit of w in four ways.

* Add a new base to a shared subset.
* Join a new base to an old one by a new shared ray.
* Add an existing base to a shared subset.
* Join two existing bases by a new shared ray.

In the last two operations the distance between the added base
and the target subset, or between the two bases, must be at least
four in the auxiliary graph. This is exactly the exclusion of a
new incidence cycle with fewer than five bases. In all four
operations check the slot and multiplicity bounds.

Conversely, from any nonsingleton connected component one can
delete a base involving just one shared ray, making that ray
private if necessary. If no such base exists, every incidence
vertex has degree at least two. Remove a base-to-ray incidence
on a cycle, removing the ray from the shared subsets if now
private. Connectivity on the bases is preserved in each case.
This proves coverage by induction starting with a single base.

The isomorphism key of the auxiliary graph refines cells by the
vector of neighbour counts to all current cells. When it cannot
refine further, it branches on which vertex of a fixed nonsingleton
cell to separate next, taking the least key over the branches.
Interchangeable vertices with identical neighbours outside their
pair require only one such branch, since swapping them preserves
the graph. At singleton cells the key is the full adjacency in
that order. Thus equal keys are isomorphic, and isomorphic graphs
have equal keys. Take unordered multisets of connected components
up to T vertices with total w, padding with isolated bases.

## 2. A table for each possible pentagon

Suppose all pentagons are transversals, so every pentagon meets
every odd hole. In particular no pentagon has two consecutive
private rays, by §1 of 052d. In the following test the base family
is fixed and the other edges can vary. For a proposed cyclic order
x₀,…,x₄, use the quantities eᵢ,aᵢ,sᵢ,bᵢ,κᵢ,kᵢ,Fᵢ of 052d. Thus eᵢ
says the edge xᵢxᵢ₊₁ is in a base, and aᵢ says it is in a base
with a shared third member.

Call an edge extra if it is in no base. Let dᵢ count extra
neighbours of xᵢ **outside** this pentagon, ignoring how many
bases they occur in. Let wᵢ count shared mates of xᵢ outside the
pentagon other than the two possible edge completions. A vertex
outside can be adjacent to two members only when completing an
edge of the pentagon. Thus |Fᵢ| = wᵢ+dᵢ and

    κᵢ = bᵢ+sᵢ+wᵢ+dᵢ.

A second lower bound on kᵢ uses all multiplicities known from the
bases and the cycle edges. Define

    Rᵢ = Σ_{u mate of xᵢ} (rᵤ−1)
         + (1−eᵢ₋₁)rᵢ₋₁ + (1−eᵢ)rᵢ₊₁,           kᵢ* = Rᵢ+dᵢ.

Then kᵢ ≥ kᵢ* ≥ κᵢ. The excess kᵢ−kᵢ* is the sum of rᵤ−1 over
the dᵢ outside extra neighbours. Enumerate the five nonnegative d
using the following tests.

1. Impose κᵢ ≥ 2+rⱼ−eᵢⱼ for both cycle neighbours xⱼ, where
   eᵢⱼ refers to their common edge. Apply (6) of 052d to kᵢ*.
   Write lᵢ for the upper bound T−rᵢ−4−[rᵢ≤2], reduced by taking
   the minimum also with T−4−kⱼ* for each extra cycle edge ij.
2. Let D count bases disjoint from the pentagon having a private
   member. At most one private member of any such base can be an
   outside neighbour, by the proof of (9) in 052d. Write H for
   the number of shared rays off the pentagon with no mate on it.
   Thus

       Σ dᵢ ≤ D+H,         Σ [dᵢ−(lᵢ−kᵢ*)]₊ ≤ D.

   The latter inequality uses kᵢ−kᵢ* to bound how many of the
   dᵢ neighbours can be shared.
3. For each vertex maximise (1+u)(κᵢ−bᵢu) for 0 ≤ u ≤ 1 and
   round up in units of .01. By (7)–(8) of 052d their sum must
   reach 26.18. For the maximum write h = κᵢ−bᵢ. Add h−bᵢ to
   κᵢ when h ≥ 2bᵢ, and h²/(4bᵢ) otherwise.
4. Apply the interval propagation of 052d §4 using four iterations
   and scale 10,000. Again, only empty intervals or a directional
   coefficient provably at most one lead to rejection here.

This is the function of the type `Signature` in the
[checker](pair_thirteen.cpp). Its internal k array holds kᵢ*.
The surviving vectors d depend just on the bases and the cyclic
order, so the checker stores them on first use, indexing by the
order starting at the least vertex and taking its lesser neighbour
first. An order is encoded by five digits in base 30.

## 3. Testing a partially built graph

At a search node retain the known edges and a symmetric relation
of possible further edges. The following tests are necessary for
a completion. Removing possibilities in any order is safe since
they can only become scarcer.

* A new edge requires distance at least four. A shorter path gives
  an unlisted base or two common perpendiculars.
* At distance four each such path closes a pentagon. Disallow the
  edge if any resulting pentagon has a private-private edge or is
  disjoint from an existing pentagon. To detect a private-private
  edge internally, form the relation of two-step walks containing
  such an edge. Compose it with the distance-at-most-two relation
  in both orders. At distance four any resulting walk is a path.
  To avoid a disjoint pentagon also form the distance-at-most-four
  relation after deleting each existing pentagon.
* Check the tables of §2 on each prospective pentagon as well as
  the existing ones. The middle vertices of all length-four paths
  between two vertices at distance four are the intersection of
  their two radius-two balls. Each determines the rest of the
  path uniquely.

When testing a table, the cycle edges are assumed present.
At xᵢ count existing outside extra neighbours. This gives a lower
bound on dᵢ. Add the number of still possible outside extra neighbours
for an upper bound, ignoring any vertex already adjacent to a
member of the cycle. Also reduce the upper bound
T−rᵢ−4−[rᵢ≤2]−Rᵢ by summing rᵤ−1 for the known outside extra
neighbours. Use the smaller of these two upper bounds.

There is an upper bound on Σ dᵢ as well. Start with the total number
of known outside extra neighbours. Add the number of possible new
shared ones, counted once each. For private ones add only the number
of disjoint bases still permitting such a neighbour, excluding those
already containing a known private one. Reject if no row of the table
fits all these bounds.

For efficiency the five d entries and their sum are compared together.
Each entry uses three bits, since every upper bound on kᵢ is at most
seven. Their sum uses five bits since outside extra neighbours are
distinct and there are at most 25 outside rays. The upper bound on
the sum also fits in five bits. Its three terms count disjoint sets
of outside rays, using one representative from each available base.
A guard bit after each field is set before subtraction, so no borrow
can cross a field boundary. A guard remains one precisely when the
corresponding difference is nonnegative.

## 4. Branching

Before branching, enumerate the initial pentagons of the graph
formed by the bases. At the least vertex of a pentagon the two
vertices at distance two are adjacent and come from different
first neighbours. Conversely each such adjacency gives a pentagon.
When adding an edge, enumerate all the resulting pentagons by walking
two steps from each end to a common middle vertex. The edge was
at distance at least four, so the five vertices are distinct.

Find a selection hitting each base once, independent for the current
edges. If some such selection has no possible new pair within it,
every completion remains colourable. Otherwise take a selection with
the fewest possible new pairs among its chosen vertices and branch
on the first pair to be added from this list. Earlier pairs are
forbidden in later branches. Any uncolourable completion must block
this selection, so one of these branches applies. A node with no
current selection at all would be reported as a failure.

The selection subroutine tries every allowed choice in a remaining
base with the fewest options. Selecting a ray covers all its bases
and excludes all neighbours. The cost of the new choice is the
number of possible new edges to earlier choices. This cost cannot
decrease, so branches unable to improve the current best may be
dropped. The selection update may use symmetric difference with the bases
through a newly selected ray. All such bases are still unmet since
a previously selected mate would have forbidden that ray.

## 5. Reproduction

Run in this directory with a C++17 compiler and Python 3.10 or later.
Leave assertions enabled.

    set -o pipefail
    g++ -std=c++17 -O3 -march=native pair_thirteen.cpp -o /tmp/pair-thirteen
    python3 -B bases_thirteen.py 29 13 4 5 | /tmp/pair-thirteen
    python3 -B bases_thirteen.py 30 13 4 5 | /tmp/pair-thirteen

The last two generator arguments are the upper bound on ray
multiplicity and the minimum number of bases on an incidence cycle.
Counts of connected structures for w from 1 to 10 are
1, 2, 4, 7, 18, 45, 123, 363, 1153 and 3847. The columns headed 2, 3 or 4
count structures by maximum multiplicity.

| n | 2 | 3 | 4 | Total | Rejected initially | Closed by search | Failures |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 426 | 4698 | 2927 | 8051 | 873 | 7178 | 0 |
| 30 | 218 | 1566 | 894 | 2678 | 248 | 2430 | 0 |

The checker reports progress for any input taking more than a
million search nodes, then prints the aggregate values below.
The 29-ray test took a few CPU minutes here. The 30-ray test
took about one CPU hour.

    input 8051 initial 873 proofs 7178 failures 0 calls 70435319 largest 1561271
    input 2678 initial 248 proofs 2430 failures 0 calls 1244585330 largest 129332635

Thus every base family closes under the assumption that all
pentagons meet all odd holes. This proves the claimed packing.
