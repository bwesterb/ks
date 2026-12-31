# Two perpendicular forced zeros on 23 rays need a fourth neighbour

**Theorem, computer-assisted.** Suppose a family of at most
23 distinct real rays in dimension three forces two perpendicular
members v,w to zero. Then there are 23 rays and **at least one
of v,w has perpendicularity degree four**. Degrees count every
perpendicularity in this family, including the pair v,w.

In equivalent terms a forced one u on 24 rays cannot be
certified with just one required basis (u,v,w) through u if
both its mates have degree at most four. The degrees in this
formulation include the contacts with u. The result uses only
the completed part through four pairs of the order-18
enumeration via
[057zzg](057zzg-always-assign-zero-on-23.md).

Here is another consequence on **21 rays**. Suppose two disjoint
pairs A,B are given. Their respective common perpendiculars
v,w are perpendicular to one another and outside the family.
Assume each is perpendicular to exactly its given pair among
the 21 rays. Then **one of A,B can be assigned two zeros**.
Indeed, otherwise adjoin v,w and impose all perpendicularities.
Neither can be one. Yet each has degree three, which the
theorem rules out.

## 1. Four contacts

By [057zzf](057zzf-perpendicular-forced-zeros.md) exactly 23 rays
are needed for perpendicular forced zeros if there are at most
23. The common perpendicular u of v,w is absent, since otherwise
adding the basis (u,v,w) would force a one on 23 rays contrary
to 057zzg. Adjoin u with this single required basis at u and
impose all geometric constraints away from u. Drop any
perpendicularities from u to the remaining 21 rays R because
we seek u zero. Every deletion other than u allows this zero
by 057zzg. Consequently every vertex other than u has degree
at least three, and lies in a required basis. At degree two a
vertex in a basis could be restored from its neighbours' values.

By [037](../prescribed/037-horizontal-choice.md) each of v,w
has degree at most five after adjoining u. Suppose both have
degree at most four. Write A,B for the respective contact sets
of v,w in R. They are disjoint by uniqueness of the common
perpendicular and have sizes one or two. Across A and B no
edge is possible. It would complete a square through v,w.
A side is called shared if it is a perpendicular pair,
forming a further basis with its mate v or w.

A colouring of R extends with u zero as follows.

* With fewer than two shared sides, it suffices to miss A
  or B, and this is necessary. Take the mate on an unhit
  side, preferring a shared side if both are unhit.
* With two shared sides one must select exactly one of
  the four contacts. This is sufficient by the same rule.

A singleton side could be missed by 057zzg. Hence **both
sides have size two**. In the first case each of A and B
individually forbids simultaneous zeros.

Let t count the triples in R. With fewer than two shared
sides t ≥ 10. Indeed, prescribe one at the mate of a shared
side if present, or at v otherwise. On the other side the
mate has no further basis. Thus one needs to meet just the
t triples of R with the specified mate selected. With both
sides shared, prescribing v at one leaves t+1 triples on
R together with w. In both cases the remaining bases are
all geometric ones on their union, covering at most 22 rays.
By [027c](../zero-arcs/027c-nine-required.md) and
[056bz](../base-types/056bz-nine-on-twenty-two.md) there
must be at least ten, so t ≥ 9 even for two shared sides.

With both sides shared, at least one member of each side
belongs to a triple of R. Otherwise suppose no member of
A belongs to such a triple. On w and R outside A take a
colouring with w zero by 057zzg. Restore A at zero and v
at one, contradicting the hypothesis. Thus at most two
vertices of R can be isolated in the graph of its triples.

## 2. Two separate minimality tests

Suppose fewer than two sides are shared. Fix either of the
two pairs P = A or P = B. Giving P two zeros in R is
impossible. **Deleting any vertex of R outside P makes
this possible.** Otherwise the remaining twenty rays must
give the unique obstruction of
[051f](../connectivity/051f-two-zero-equality.md), verified in
[056bi](../base-types/056bi-two-zero-cost.md). The common
perpendicular of P would be perpendicular to a third
member of R. This contradicts the prescribed contact sets.

Thus every x in R outside P lies in a triple of R, and it
has degree at least three in R, even **ignoring extra edges
from x to P**. Indeed those edges impose no restriction
under the prescription and x at lower degree could be
restored after deletion. Here an extra edge lies in no
triple of R. This holds for both disjoint P, so all of R
is covered by its triples and has degree at least three
there when counting also its extra edges.

These conclusions still hold in any subgraph retaining the
triples of R and making the particular two zeros impossible.
For deletions, a colouring in the actual graph works in
every subgraph. We use both tests separately in the search.

## 3. Generating placements

The [checker](one_wing_24.cpp) uses the relabelling and
geometry tests of [051k](../connectivity/051k-degree-four.md).
First generate all graphs of t triples on 21 vertices, with
isolates allowed. Each new triple uses corners at pairwise
distance at least four, allowing infinite distance. Otherwise
it would repeat an edge, give a second completion or make a
square. The full adjacency key identifies only isomorphic graphs.

For a vertex x in R the endpoints of nonbacktracking two-step
walks from x are all distinct. Use the resulting inequality

    1 + Σ over neighbours y of x of (deg(y)−1) ≤ N.           (1)

For N = 24 use the graph including u, where no x in R
is adjacent to u. Every neighbour therefore has degree at
least three. In particular x has degree at most eleven,
so appears in at most five triples of R. For fewer than two
shared sides also apply (1) inside R with N = 21 by §2.
In a partial graph use the maximum of three and the current
degree at each neighbour, and charge two for each neighbour
needed to bring x itself up to degree three. A further edge
at x is possible only if the existing neighbours leave room
for at least two in (1).

Try both contact pairs and the shared statuses. Members of
one pair cannot be adjacent in the initial graph of triples,
nor can they have a common neighbour there. A shared pair
must admit the addition of its edge, so it has initial
distance at least four. Require disjoint sides with no edges
across them and include any isolated vertices as in §1.
For symmetry put a sole shared side first, and otherwise
order the two pairs. Among twin vertices of the initial
graph prefer larger indices in the union of the pairs.
These are swaps of vertices with identical neighbours apart
from each other. Add the prescribed incidences and reject
squares.

## 4. Blocking selections

For the initial triples, generate all independent selections
meeting them and omitting isolated vertices. Keep the rows
that extend by §1, respecting the edge in each shared pair.
With two shared sides, if a selection misses all contacts,
also try adding each isolated contact to it. This lists all
possible starting rows.

A further real edge must have distance at least four in the
current graph. No triangle in R was omitted and triangles
through v or w were already installed. Fix a minimal list of
further edges blocking all starting rows. Every such edge has
a witness row blocked only by that edge. Thus each still
needed edge joins two vertices together in a surviving row.

With two shared sides the final graph must have each vertex
outside u of degree at least three, by the deletion argument
of §1. At a current degree below three, some further edge
incident to this vertex must occur in a surviving row. With
fewer than two shared sides, apply §2 for **each** missed pair
P. If x outside P is below degree three ignoring extra edges
to P, a further incident edge must occur in a surviving row
missing P. Indeed, among the remaining edges of the target
list choose a minimal subset blocking just the surviving rows
missing P. An incident edge is necessary by §2 and its private
witness is one of these rows. The same test applies to a
single P before placing the other side, still treating any
further edges within R as optional.

Branch on a shortest list, either at one of these degree
deficits or among the possible edges in a surviving row.
An empty list excludes that branch. For later choices ban
the earlier candidates in the list. Keep the lexicographically
largest completed matrix under transpositions of twins of
the graph with the placements installed. Compare rows in
decreasing vertex order, with entries in increasing order.
The test uses only differences already determined even
allowing all remaining possible edges.

When all rows are blocked, apply the strict comparisons and
ordered quadrant test of 051k, then the squared-cosine tests
at depths 1, 8 and 34. Strict comparisons are also tested
on the initial triples and after placing the sides.

## 5. Verification

Compile and run from this directory with C++20 and assertions
enabled. A warning about the renamed old entry point is
harmless since that function is never called.

    g++ -std=c++20 -O3 -march=native one_wing_24.cpp -o /tmp/ks-one-wing
    /tmp/ks-one-wing

Two optional arguments specify an inclusive range of t.

The full check visits 28071 keys. The counts of initial graphs
through all 21 vertices, permitting up to two isolates, are

| t | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Graphs | 794 | 3595 | 8275 | 9611 | 4048 | 438 | 4 |

For d shared sides, the following counts are total placements
passed to the solver, those starting recursion, search nodes,
terminal tests, interval tests and unresolved cases.

| d | Placements | Starts | Nodes | Terminal tests | Interval tests | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 14292774 | 14290308 | 1703011630 | 10882842 | 193489 | 0 |
| 1 | 11131694 | 10281373 | 476934055 | 880567 | 3819 | 0 |
| 2 | 4302123 | 3715231 | 392279851 | 2945702 | 7699 | 0 |

The full run took about 46 minutes on one core.

## 6. Four forced ones

Together with [057zzn](057zzn-four-ones.md), this shows
that in a colourable system of 24 real rays with all
geometric constraints, if four distinct rays are forced to
one, **some forced one has a mate of degree five**.
Indeed if all such mates have degree at most four, each
forced one must occur at least twice by the present theorem
and then 057zzn applies. The upper bound of five is by 037.
In particular this is necessary on the 24-ray side in
[072c](../rigid-pieces/072c-splitting-rigid-pieces.md).
