# Eleven geometric bases on 25 real rays cannot force four ones

**Theorem, computer-assisted.** On at most 25 distinct real
rays in dimension three with at most eleven geometric bases,
**at most three rays can be forced to one** in a colourable
system. Impose all perpendicularities and select exactly one
member of each basis.

Thus the 25-ray part of the exceptional matching partition of
[072c](../rigid-pieces/072c-splitting-rigid-pieces.md) would
require at least twelve bases. The full 31-ray family would
then have at least fourteen.

In the search it is helpful to use partial information in both
directions. Selections omitting a marked ray need a further
blocking edge. Selections containing all four marks govern
which other rays have already become compulsory, and which
can never receive one.

## 1. Local conditions

By [057zzw](057zzw-four-forced.md) and
[057zzx](057zzx-five-selected.md), we can take exactly
25 rays all covered, exactly eleven bases, and a set F of
four specified forced ones. Every geometric colouring has
at least six selected rays. Call a ray private if it occurs
only once, a basis loose if all its slots are private, and
two members of a basis mates. Let r count occurrences.
Extra edges are perpendicularities outside the bases.

Keep every basis and thin the extra edges to any list still
forcing F. Every ray then has degree at least three. In fact,
for a private ray x and any p in F different from x, x needs
at least one extra edge to a ray other than p. Delete x.
The remaining at most ten geometric bases on 24 rays permit
p zero by [056bq](../base-types/056bq-ten-forcing-one.md)
and [057c](../type-costs/057c-one-and-two-terminal-table.md).
If x has no such extra edge we can restore x by reading
its mates, a contradiction.

For a ray j forced to zero in the thinned graph the
following conditions hold. They also hold when this zero
is known only in the full geometric graph.

1. We have r(j) ≤ 2. Selecting j would leave at most
   eight bases if it occurred more often, possible by
   [027c](../zero-arcs/027c-nine-required.md).
2. If r(j) = 2, at least three of its four mates occur
   more than once. Indeed, omit both bases at j and try
   selecting j on the remaining nine. Failure requires
   at least 23 covered rays by
   [056bz](../base-types/056bz-nine-on-twenty-two.md).
   The omitted bases lose j and its private mates.
3. Still with r(j) = 2 require

       h(z) = r(z) − [z,j mates] ≤ 2,        Σ h(z) ≤ 6,

   for neighbours z of j, by
   [056bp10](../base-types/056bp10-no-threefold-horizontal.md)
   and [056am](../base-types/056am-two-full-triples.md)
   on those nine bases. Each positive h counts occurrences
   of a neighbour in the nine. At most one such neighbour
   occurs in any one basis.
4. Every neighbour of a forced one has degree at most
   six by [037](../prescribed/037-horizontal-choice.md).
   This condition can be applied whenever such a neighbour
   is identified.

The nine bases in items 2 and 3 are precisely the geometric
bases on their union since j is missing. Taking all
perpendicularities can only strengthen impossibility.

## 2. Incidence patterns

The [checker](eleven_four.cpp) constructs the graph on the
eleven bases joining two whenever they meet. An r-fold ray
with r ≥ 2 contributes a clique of size r, at a cost of
r−1 towards the total excess 33−25 = 8. Insert the cliques
in nonincreasing order of size at pairwise distances at
least four in the current graph. Indeed two bases cannot
share two rays, a triangle on distinct intersection rays
would force the bases to coincide, and a shortest cycle
of four intersections on distinct rays would give a square
of rays. These also show that all maximal cliques on at
least two vertices are exactly the contributions of the
repeated rays.

Recover the shared rays, allow at most three slots per
basis, and fill remaining slots with private rays. Apply
the strict projection tests of
[051k §4](../connectivity/051k-degree-four.md). Mark four
independent vertices, requiring all known neighbours of
the marks to pass §1. Private slots in the same basis
are interchangeable. Use graph relabelling from 051k
to suppress duplicates throughout, marking F by loops
in the final key.

There are 945 patterns before testing the four marks,
124 eligible for marking, 711 markings tried and
356 distinct marked graphs. Exactly ten have four loose
bases, and none have more. We describe these ten
separately in §§6–7.

## 3. Covering the bad selections for up to three loose bases

Use a minimal list of extra edges still forcing F. Begin
by enumerating the retained edges between loose bases,
suppressing duplicate graphs with marked F. In any
edge addition require the ends to have current distance
at least four, since the bases are all known and no square
is possible.

Enumerate the current independent selections meeting
all bases. Call one good if it contains F and bad
otherwise. A solution must keep some good selection
and block every bad selection. Use P for the intersection
of the good selections, and Z for the complement of
their union. In any extension still forcing F, all of
P will be forced to one and all of Z to zero. Recompute
these sets as edges are added, and use §1.

Every needed further edge has its endpoints together in a
current bad selection. Indeed an eventual minimal list has
a witness for each of its edges upon removing that edge.
Thus we may limit available edges to those occurring
in bad selections. For each such selection branch on
an available edge within it, or use one of the needs
below. Choose a shortest list and ban earlier alternatives
in that list when trying each option. Following the first
edge of a target minimal list at every branch suffices.

As in [057zzaf §5](057zzaf-ten-bases-twenty-five.md),
use comparisons between vertices that can be swapped
after fixing the inter-loose edges, respecting F. At
each vertex i require

    number of extras at i + Σ_{j adjacent to i} (max(3,degree(j))−1) ≤ 24.

The endpoints of nonbacktracking two-step walks from i
are distinct by square exclusion. None equals an extra
neighbour of i since that would complete a basis on
an extra edge. This proves the bound, also used to
test prospective edges.

## 4. Restoring a slot after deletion

Call an extra edge from a private cubic x to its unique
outside neighbour y an arrow x to y. Require the following
in the thinned graph.

* An arrow cannot target P, by the deletion proof
  of §1 applied with a member of P.
* If x is in a loose basis, it cannot point to a
  private mate of F by [057zzo](057zzo-loose-cubic.md).
  Moreover a private mate in a loose basis through F
  needs degree at least four. Otherwise omit the basis,
  give its possible target zero on the other 22 rays
  by [057zzg](057zzg-always-assign-zero-on-23.md) and
  select the mate.
* For an arrow x to a private y, no private mate t of y can
  also be cubic if the bases of x and t together lose
  at least three private slots. These bases are disjoint
  as y is an extra neighbour of x. Omit them and
  prescribe zero to the target of t and a member of
  F outside the two bases. Use their common perpendicular
  on the remaining nine geometric bases covering at most
  22 rays by 056bz. Give y zero by privacy. Restore t
  and x if needed. The two sources are compatible since
  the first has just y as extra neighbour.
* Another forbidden target is a neighbour of a different
  j in Z when the basis B of x can be omitted while
  selecting j as described just below. In fact j then
  cannot belong to B, since y cannot also be adjacent
  to a second member of B. Restore x if needed with
  y already zero.

Suppose j is in Z, i is a slot of B distinct from j,
and i,j are currently nonadjacent. To omit B while
selecting j, also drop the bases through j.

* If r(j) = 2, use 027c on the eight remaining bases.
* If j is private, require B to have a private slot
  and B together with the basis of j to lose at least
  three private slots. Use 056bz on at most 22 rays.
  The two omitted bases each lose a slot, so exactly
  the nine required bases remain.

Restore the bases through j by selecting it. B must
be missed in the target list. To restore B at i,
erase any selections at private mates of i outside B.
An edge at i to a neighbour of j in the current graph
cannot block this restoration. Thus, unless some
other current blocker remains, a further edge at i is
needed. In this case restoring i in the current list
would give a bad selection containing i and j, so we
can branch on edges at i in those selections, including
the possible edge ij.

Similarly if B contains a private slot, omit B and
prescribe p zero for any p in P other than i by 056bq
on at most 24 rays. If p itself is lost set it to zero.
Try the same restoration, now ignoring any edge to p.
A required new edge at i can be sought in bad
selections containing i and omitting p.

For degree propagation, determine which private slots
could still have only one extra neighbour by the arrow
rules. If none is possible at a slot, require two
extra edges there. If only one extra neighbour is
available it is a compulsory arrow. Apply the rule
concerning t also to these compulsory arrows.

## 5. More tests on the possible edges

For each j in Z with r(j) = 2 use the nine bases away
from it. Those meeting a known neighbour of j become
binary pairs if we prescribe j at one. By
[056ae](../base-types/056ae-blockers-on-both-sides.md)
at most two such pairs can have an endpoint with fewer
than two distinct active blockers. For an upper bound
on possible blockers use neighbours already present or
still possible. Omit j, its known neighbours, members
of the endpoint's basis and all private mates of the
endpoint. Indeed a private mate in a different basis
of the endpoint has no occurrence in a basis disjoint
from the one under consideration. For 056ae restore all
missing perpendicularities at j and at inactive rays.
Keep only the thinned constraints between active rays.
The contradiction remains and no extra active blocker
arises from these restorations.

Some current good selection is a genuine colouring, so
has size at least six. In it each p in P must have a
basis such that **both** other slots are blocked by other
selections in the final retained graph. Otherwise switch
off p and take an unblocked mate in every basis through p.
Those choices are compatible since they lie in the same
plane in different orthogonal pairs. This also applies
if p has just one basis. Try every large enough good
selection using present and possible edges. If exactly
one basis can serve at p, each of its mates needs
an edge to a selected ray other than p in the union
of the surviving good selections.

Apply strict projections at each step. Once there are
no further needs and no surviving bad selections, apply
the squared-cosine interval tests at depths 1, 8 and 34.

## 6. The thirteen rays outside four loose bases

Use full graphs for this case. On the thirteen remaining
rays R the generator gives only these two basis lists,
ignoring the position of F.

| First | Second |
|---|---|
| 0 1 2 | 4 5 6 |
| 3 5 7 | 0 1 7 |
| 0 3 8 | 0 2 8 |
| 1 4 9 | 0 3 9 |
| 2 6 10 | 1 4 10 |
| 4 5 11 | 2 5 11 |
| 6 7 12 | 3 6 12 |

**There is no extra edge inside R.** By distance alone
the second pattern has none, and the only possibilities
in the first are 9 with 12 and 10 with 11. In the first
take 0,1,2 as the coordinate axes. Using distinctness
and orthogonality choose representatives

    3 = (0,1,a),          5 = (b,−a,1),     7 = (1+a²,ab,−b),

where a,b are nonzero. Indeed the last coordinate of 5
cannot vanish since otherwise 5 would equal 0. Put
c = 1+a². Use the resulting representatives

     4 = (1,0,−b),        6 = (−ab,c,0),
     9 = (−b,0,−1),      10 = (−c,−ab,0),
    11 = (−ab,−1−b²,−a), 12 = (−bc,−ab²,−c²−a²b²).

The two proposed dot products are b²c+c²+a²b² and
ab(2+a²+b²), neither zero.

There are only fourteen and fifteen colourings of R
respectively. This permits a small alternative to
branching on individual edges.

## 7. Neighbour sets for the twelve loose slots

The [second solver](four_loose.hpp) first fixes all
edges among the twelve loose slots, up to relabelling
preserving the loose members of F. Use a separate
variable for each loose slot i. Its value is its set
of neighbours in R. No two members are adjacent or
have a common neighbour in R. Enumerate these possible
sets once including the empty set.

For two variables their sets intersect in at most one
member. If the loose slots have a common neighbour in
the loose graph the sets are disjoint. If adjacent,
the sets are disjoint with independent union. These
are just the square and triangle exclusions. Within
a loose basis order the values of any interchangeable
unmarked slots. Apply §1 and the arrow rules of §4
where determined. In particular every private vertex
of R needs some contact. If none of its possible
targets can be the sole one, it needs two different
loose bases, since contacts to any one basis are
unique.

Enumerate independent selections s in R and independent
choices t of one slot per loose basis within the loose
graph. Whenever s together with t omits a mark, at
least one chosen loose slot in t must be blocked by s.
For each s take a mask M of loose slots whose current
domains allow a contact to s. If any corresponding bad
t misses M the case is impossible. Where it meets M
in a singleton, require that variable to contact s.
The mask computations use tables for all 4096 values
of M, according to whether the old marks all occur in s.

Some s,t containing all marks must still work. For
each such pair require that every loose slot in t
can avoid s, and that each possible replacement of
a selected loose mark by a mate, if compatible with
the other loose choices, could be blocked by s. Reject
if no pair qualifies. For a unique qualifying pair
impose its requirements.

Iterate these rules and the compatibility constraints
from each singleton domain. Branch on all values of
a smallest remaining domain with more than one choice.
At a full assignment use the degree and multiplicity
bounds, strict projections, the determinant signs
from 057zzaf §4 and the same interval tests as in §5.

## 8. Reproduction

From this directory use C++20 with assertions enabled.
The renamed old entry point may generate a warning.

    g++ -std=c++20 -O3 -march=native eleven_four.cpp -o /tmp/eleven-four
    /tmp/eleven-four 25 11 4 > /tmp/eleven-marked
    /tmp/eleven-four 25 11 0 < /tmp/eleven-marked

The lines in the marked file can be split into batches
or reordered for scheduling. The two solvers print
separate cumulative counts.

On the 346 inputs with at most three loose bases, the
first solver traversed 1,200,418,166 nodes. All 295
completions passed strict projection and all 295 failed
the squared-cosine tests. The run took about 4,698 CPU
seconds.

On the ten inputs with four loose bases, 8,366 loose
graphs required 1,172,673,253 nodes and reached 192,810
full assignments. None reached interval testing. The run
took about 223 CPU seconds.
