# Eleven bases at the sharp twenty-ray two-zero threshold

**Theorem, computer-assisted.** On at most twenty distinct real
rays in dimension three, forbidding 00 at two specified rays
requires the complete graph of constraints of
[051c](../connectivity/051c-sharp-two-zeros.md), up to a common
orthogonal transformation and relabelling. **All eleven bases
and all five extra perpendicular pairs are necessary.** In
particular, twenty rays cannot forbid 00 at two perpendicular
rays. The marked pair in the unique example has absolute
normalised inner product 2/11.

This finishes [051f](../connectivity/051f-two-zero-equality.md).
It does not require the general order-18 searches with five
or six pair contexts. The additional ingredient is a capacity
bound for endpoints sharing a horizontal normal.

## 1. Two groups

Use the proof of 051f through the reduction to eighteen variables.
By 051c exactly twenty rays are needed, and the common
perpendicular of the two terminals is absent. On setting the
terminals zero every required basis is a triangle of variables
or a pair completed by one of the terminals. Work initially with
all geometric bases and pairs. Any weaker counterexample also
rules out 00 with all constraints imposed.

Retain all variable triangles, an essential list of k pair
contexts, and then an essential set of further perpendicular
pairs as in [028b](../active-audit/028b-context-search-and-rigidity.md).
All eighteen variables are necessary by 051c. Each terminal
must still complete at least one pair, since otherwise one zero
prescription on at most nineteen rays would be impossible,
contrary to [037b](../prescribed/037b-forced-one.md).

Give the variables their graph of retained perpendicularities.
For a pair (a,b) put

    D(a,b) = N(a) ∪ N(b).

The two neighbourhoods are disjoint, since the terminal completing
the pair is its unique common perpendicular. If two pair contexts
use the same terminal their D sets are disjoint as well, by
051f. Thus the sum of endpoint degrees in one terminal group
is at most eighteen.

Both endpoints of a retained pair have degree at least two
in the variable graph. Otherwise drop the context, colour, and
in case of a miss choose the endpoint with no neighbour except
its mate. This contradicts essentiality. In particular there
are **at most four pairs per group**. Even in a partial graph
g during the search, the pairs assigned to one group satisfy

    Σ over their endpoints v of max(2,deg_g(v)) ≤ 18.              (1)

## 2. Two searches

For k ≤ 4 use the original order-18 context search of 028b.
Keep all raw survivors, before any filter requiring nonzero
inner products with the state. There is one graph with k = 2,
699 with k = 3 and 18,113 with k = 4. Assign the pairs to two
nonempty groups up to swapping them, enforcing disjoint D sets
within each group. Add the terminals with their required
contacts. Among 6,024 assignments just one survives interval
depth one. The marked graph is the graph of 051c.

For 5 ≤ k ≤ 8 use the same generator, with the following
changes in [pair_normals.hpp](pair_normals.hpp).

* During construction of the variable triangles and at every
  node of the search for extra perpendicular pairs, require
  some partition into two nonempty groups obeying (1) and the
  disjointness of D within each group. This is invariant under
  permutations of the pairs and swaps within a pair. It need
  not commit to any particular partition.
* At the final geometric test iterate over every such partition,
  up to swapping the two groups. Add the two actual terminals
  with their contacts to the grouped endpoints. Apply
  [squared_intervals.hpp](../squared_intervals.hpp) at depth
  one directly. For speed, skip repeat graphs after permuting
  vertices by a refinement order. The key stores **every**
  adjacency, so ties or collisions in determining the order
  can only cause repeat work.

The search covers 7,663 bare context graphs, 1,276,461,250
nodes and 10,372,948 covers. Of these 2,848,417 pass minimality
and give 3,339,414 assignments. The interval test refutes
all 137,336 grouped graphs.

Now use the coordinate calculation in 051f to conclude rigidity,
including any omitted contacts. Finally in this one configuration
delete each of the eleven basis requirements separately, keeping
all perpendicularities. Each deletion allows 00. The same holds
on deleting any one of the five extra pairs instead. Thus no
proper sublist of these conditions suffices.

## 3. Three coplanar terminals at 21 rays

Suppose exactly nine geometric bases cover 21 rays and 000
is impossible at three distinct coplanar terminals. Then **the
three terminals have total basis multiplicity at least five**.

Indeed choose their common normal, adjoining it if absent.
Selecting this normal is impossible. By
[027c](../zero-arcs/027c-nine-required.md) it is absent, since
it would occur in a basis and meet it. In particular no basis
has two terminals. Retain all eighteen remaining variables as
in §1. Every one of the nine bases is necessary since the
normal could be selected on any eight. Hence every variable
is necessary, and each of the three terminals completes at
least one pair.

If k ≤ 4 then k = 3 or 4. In the first search keep the graphs
with exactly nine contexts, counting variable triangles plus
retained pairs. Assign the pairs to three nonempty groups, up
to permutation, enforcing disjoint D sets within a group.
Add their terminals and the common normal. For k = 3 the
seven graphs give seven assignments. For k = 4 the 2,391
graphs give 3,964 assignments. At interval depths one, eight
and 34 there remain seven, six and zero graphs respectively.

## 4. Consequences

* **Degree of a forced zero.** On at most 21 rays a forced zero
  v has degree at least three. Otherwise deleting v requires
  that its two neighbours forbid 00. Fewer neighbours are
  impossible by 037b. By the theorem the two neighbours have
  a common perpendicular also perpendicular to a third ray of
  their 20-ray system. That common perpendicular is v, a
  contradiction. The integer example of
  [051e](../connectivity/051e-integer-forced-zero.md) attains
  degree three.
* **A single basis at a forced one.** Suppose 23 rays force u
  to one and its only basis is (u,a,b). Both mates must belong
  to a second basis. In fact each has at most two neighbours
  among the twenty other rays R by
  [037](../prescribed/037-horizontal-choice.md). If at most
  one mate has a second basis, any colouring of R missing the
  neighbours of one mate extends with u zero. Select the mate
  whose neighbours are missed. If both sides are missed, give
  priority to the shared mate if present. Consequently each
  neighbour set must consist of two rays forbidding 00 on R.
  These sets are disjoint by uniqueness of the common
  perpendicular, contradicting uniqueness of the marked pair.
* **Two perpendicular forced zeros.** Let R have at most ten
  required bases and force two perpendicular rays u,w to zero.
  Allow either or both to be external, retaining only the
  requirements of R and all perpendicularities. Then |R| ≥ 21.
  Otherwise adjoin u,w and their common perpendicular a if
  needed, and require the basis (a,u,w). Now a is forced to
  one. By 037b this requires 23 rays, so all three are new
  and |R| = 20. By 037 each of u,w has degree at most four,
  hence at most two neighbours in R. These neighbours in R
  must forbid simultaneous zeros. This is impossible on at
  most ten bases by the theorem.

For [056bh §2](056bh-cubic-arrows.md) an equality union at two
targets now needs at least **21 residual rays**. In the
equality case d = T−9 of §4 there, the nine residual bases
force both nonendpoint slots of a leaf to zero. Hence the
residual bases again cover at least 21 rays. A two-basis tree
then costs at least 27 rays overall. For d ≥ 3 the stronger
bound is

    n ≥ 21 + 2(d−1) + 4 = 23 + 2d.

Indeed at least four distinct nonendpoint slots occur in such
a tree. Two leaves already give at least three. In case of
only three, call their pairs of slots {h,p} and {h,q}. The
common perpendicular to h,p is the first leaf endpoint, so
p and q are nonorthogonal. There cannot be a third leaf using
two of these slots. The tree is therefore a path. The internal
basis next to the first leaf has a nonendpoint slot which
cannot coincide with h or p, since linked bases are disjoint.
Using q would give a square through the two linked endpoints
and h,q. This proves the bound.

At T = 12 and n = 29 a three-basis mutual tree would thus
require the two leaves to share a ray. At n ≤ 30 and T ≥ 13
**no** mutual tree can have T−9 bases.

## 5. Verification

From this directory, the first two commands regenerate the
order-18 log covering k = 0 through 4 if needed. No other log
from that enumeration is required.

    g++ -std=c++20 -O3 -march=native -DKS_ENUM18 ../active-audit/classify.cpp -o /tmp/ctx18
    /tmp/ctx18 18 0 4 > /tmp/k04
    python3 -B four_cost.py /tmp/k04
    python3 -B pair_normals.py

The [small-k checker](four_cost.py) checks the log counts,
the two-label test of 051f, the deletion tests on the example
and §3. The [large-k driver](pair_normals.py) makes a temporary
copy of the 028b generator with the three search hooks described
in §2, then compiles and runs it. Use assertions throughout.
