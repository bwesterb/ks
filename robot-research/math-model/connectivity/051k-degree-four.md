# Pairing the outside contacts of a forced one

Suppose X consists of 24 distinct real rays in dimension three. Fix
u in X. Impose every perpendicular pair and basis. Assume

1. u cannot receive zero, but can receive zero after deleting any
   other ray,
2. every mate of u in a basis has degree at most four.

Write r for the number of bases through u. A mate is called shared
here if it belongs to a second basis. Write c for the number of bases
through u in which **both** mates are shared.

**Theorem under these two hypotheses, computer-assisted.** Either
r ≤ 2 or r = 3 and c = 0.

This finite result is independent of the order-18 enumeration.
If the tests of [051f](051f-two-zero-equality.md),
[051g](051g-low-degree-mates.md) and [051j](051j-five-horizontal.md)
succeed on the full enumeration, both hypotheses necessarily hold
in every 24-ray system forcing a one. This would restrict what
remains to be checked at order 24. A [25-ray integer example](../../experiments/forced-rays/always-1-on-25.txt)
has r = 4, c = 1 and passes the same tests at its own order.

## 1. Reduce to three- and four-element requirements

The r bases have the form (u,aᵢ,bᵢ) with all mates distinct. Let H
consist of the 2r mates and let R be the m = 23−2r other rays,
excluding u. No ray of R is perpendicular to two members of H,
since their common perpendicular is u. Within H each perpendicular
pair is already accounted for. Thus the sets

    Aᵢ = N(aᵢ) ∩ R,                  Bᵢ = N(bᵢ) ∩ R

are all disjoint. They have size one or two. Indeed every vertex
except u has degree at least three, since it is in a base by
minimality and a degree-two ray can always be restored from its
mates. A shared mate necessarily has two perpendicular neighbours
in its set. It follows that

    m ≥ 2r+2c,                       4r+2c ≤ 23.

In particular r ≤ 5. We allow any other contacts of u, which impose
no restriction when u is zero.

With u zero we must select one of aᵢ and bᵢ. Thus in R selecting
a ray of Aᵢ together with one of Bᵢ is prohibited. Call these
prohibitions virtual conflicts. There is a second requirement
exactly when both mates are shared. In this case one ray of
Aᵢ ∪ Bᵢ must be selected. This gives a four-element requirement
with exactly one selection, since each side is an edge.

Conversely, an independent set in R respecting the virtual conflicts
and hitting all its bases and four-element requirements gives a
colouring with u zero. When just one side is hit, select the mate on
the other side. If neither is hit, choose the shared mate when there
is one, and either otherwise. This handles every basis. The
four-element requirements are essential to this description.

In particular **every vertex of R is covered** by these bases and
four-element requirements. Suppose x is uncovered. Delete it and
take a colouring with u zero. Restore x at zero, keeping all other
values in R. The virtual conflicts are still respected and every
positive requirement was already present after deletion. The preceding
construction reassigns the mates if necessary, a contradiction.

## 2. Use minimality twice

For the initial graph in R keep all triangle edges, the specified
two edges within each four-element requirement, and all virtual
conflicts of those requirements. Retain the r bases through u and
the mandatory contacts at their c doubly shared pairs. When c is
zero also retain **all** other real edges in R from the start.
This defines
the initial rows, all independent sets of R hitting its triangles
and four-element requirements. Since R is covered, no unnecessary
vertices occur in a row.

Each actual solution giving u zero would correspond to one row.
To block them all, use the following data taken from X.

* When c is positive, additional real edges of R kill rows
  selecting both ends.
* For each ordinary pair of mates, meaning each of the remaining
  r−c pairs, use their individual contacts in R. A row is killed
  when it selects a contact on each side.

Choose an inclusion-minimal list of these additional edges and
individual contacts still killing every row. The resulting graph
on all 24 rays, even with other geometric edges dropped, forbids
u zero. The initial requirements and each retained conflict are
necessary conditions for any such colouring. In particular removing
one of the 24 vertices other than u must allow u zero, since
a colouring of the actual deletion works on this subgraph.

This yields useful checks at two levels.

* Every vertex except u must still have degree at least three.
  Every ordinary mate therefore retains a contact. For each
  vertex except u we can also test the actual deletion directly.
* Each additional real edge needs a row killed only by it.
  Each retained ordinary contact x needs a row killed by its
  pair of mates alone, selecting x alone among that side's
  contacts. Indeed another selected contact on the same side
  would preserve this conflict on deleting x's incidence.
  It is safe to omit some additional edges from these checks.
  The code omits real edges that are now in a triangle, for
  instance when two contacts were assigned to the same mate.

## 3. Generating and blocking the rows

The [checker](degree_four.cpp) numbers R first, H next, and u
last. Start with the c disjoint groups of four, their mates and
the bases at these mates. In R add triangles whose corners have
pairwise distance at least four, including infinite distance.
This generates every possibility by the square-free property.
An old path of length two would use up a common perpendicular
of two corners, necessarily the third, and an old path of length
three would give a square. Neither is possible when inserting
the distinct triangles first. The recursion tries the conflict
test whenever R is covered and still continues adding triangles.

Graph keys use the full adjacency matrix after relabelling as
in [028b](../active-audit/028b-context-search-and-rigidity.md).
For the key alone, put a loop on each of the 2c mates present.
For c positive the pole is the only unmarked vertex adjacent to
more than one marked vertex. Thus the roles are recoverable,
including the grouping into fours. With c zero only R is used
for this key.

For c zero, after each covering graph of triangles a further
recursion adds arbitrary extra edges in R between vertices at
distance at least four. These edges can be recovered as precisely
the edges lying in no residual triangle. The same relabelling
procedure removes isomorphic graphs after each insertion.
We may start blocking the rows at any stage, with the current
graph on R fixed. A remaining vertex of degree two in R must
still get a contact. The total number of contacts at the 2r mates
can never exceed 4r.

Given the rows still to be killed, choose one. Some pair x,y
of its members must be a conflict. Branch on every candidate.

* When c is positive, a real edge must not create a square or a missing initial
  triangle of R. A common neighbour in H is possible. There
  can be two contacts on one side becoming a secondary base
  as we insert the edge, provided the opposite side does not
  also have such a base.
* For a virtual conflict, put x and y on opposite sides of
  an ordinary pair. We may use an existing pair, with either
  orientation, or start a fresh pair with x on the first side
  by symmetry. A vertex cannot take a second mate, each side
  has capacity two and a new contact cannot close a square.
  Reject choices making both ordinary mates shared.

There is also a second way to choose the next branch, using
a vertex x whose current degree is still below three. Some
further real edge in R, or an ordinary mate contact at x,
must occur in the minimal cover. The private witness row of
this edge or contact is currently unkilled and contains x and
some y in the conflict. Thus we can equally branch over all
possible partners y for x. At most two degree deficits can use
the same witness row. The pair chosen to drive a branch
must occur together in a currently unkilled row. Other pair
conflicts implied by its contacts may be added freely except
for the bans below.

Mark earlier pairs in the same branching list forbidden as
conflicts for later branches. One may follow the earliest conflict of the
target cover. When assigning a vertex to a side, check every
newly implied conflict against these bans. After an insertion
all newly killed rows contain x or y, so testing their incident
conflicts suffices.

There must remain two available vertices and at least one
unkilled row for each fresh ordinary pair. In particular each
such pair has two fresh vertices together in a row. The code overestimates
the possible remaining edges and virtual conflicts at each
vertex, dropping a branch that cannot reach degree three.
It also keeps the lexicographically largest conflict matrix
under transpositions of vertices with identical neighbours
apart from each other. These transpositions preserve the initial
requirements. A comparison is used only when the first possible
difference is decided for both rows. Finally it checks the
minimality conditions of §2 on completed covers.

## 4. Geometry at every vertex

The projection cycle test from 028b can be used at every vertex
v throughout the search. If h is a neighbour of v and (h,x,y)
a basis with v distinct from x,y, call x,y paired for this test.
Such pairs form a matching since v and x have a unique common
perpendicular. For p(z) = |v·z|² on unit representatives we have

    p(x)+p(y) = 1,          0 < p(x),p(y) < 1.

If z is another paired vertex perpendicular to y, with z distinct
from x, we have p(z) < p(x). Indeed equality requires v in the
plane of y,z, making z the same ray as x. Thus the arrows from x
to such z cannot have a directed cycle. Repeatedly discard a
vertex without an outgoing arrow. A nonempty stable remainder
excludes the graph. The checker skips poles with fewer than
three pairs.

After this, the combinatorial checks and §5, require every
surviving graph to be refuted by the
[squared-cosine interval filter](../squared_intervals.hpp)
at depth two.

## 5. A quadrant colouring with ordered angles

Here is a geometric test that does most of the remaining work. It
uses the projections of [024d](../single-centre/024d-five-untouched.md)
and keeps the order of the angles **within** the quadrants.

Orient representative vectors of R to have nonnegative component
along u, breaking ties arbitrarily, and project onto the plane
normal to u. None of the planar projections vanishes. Choose a
generic origin for the azimuth, avoiding quadrant boundaries, and
express each angle as

    θ(x) = 90° k(x) + φ(x),         k(x) ∈ {0,1,2,3},     0 < φ(x) < 90°.

Two perpendicular rays have planar dot product nonpositive. Thus
their colours k differ. If both have nonzero component along u
that dot product is strictly negative. In particular

    x ⟂ y,       k(y) = k(x)+1 mod 4       ⇒       φ(x) < φ(y)       (1)

for such a pair.

A contact of a mate in the current graph is certainly nonhorizontal.
If horizontal, it would equal the opposite mate, the unique common
perpendicular of u and that mate. A neighbour in R of such a contact
is also certainly nonhorizontal. Otherwise it would equal the
contact's mate. Apply (1) only between vertices thus certified.
This precaution allows missing geometric edges.

All contacts of a given mate project onto one line, and the lines
for opposite mates are perpendicular. Consequently

* colours have equal parity on the same side and opposite parity
  on opposite sides,
* all contacts of a pair of mates have the **same** φ.

Enumerate the four-colourings of the real edges of R with the
stated parity conditions. By rotation and reflection, fix one
contact on each side of the first pair to colours 0 and 1
respectively. For each colouring identify the forced equalities
of φ, and test the strict arrows (1) after identification by
discarding sinks. Some colouring must leave no directed cycle.

In particular for r = 5, every graph reaching this test is
excluded by it, with no interval computation. This test is specific
to real rays. An accepted colouring alone gives no embedding.

## 6. Reproduction

From this directory use C++20 with assertions enabled.

    g++ -std=c++20 -O3 -march=native degree_four.cpp -o /tmp/ks-degree-four
    python3 -B mate_example.py /tmp/ks-degree-four
    for args in "5 1" "5 0" "4 3" "4 2" "4 1" "4 0" "3 3" "3 2" "3 1"
    do /tmp/ks-degree-four $args || exit
    done

The arguments are r and c. The order-25 [positive check](mate_example.py)
passes only the mandatory graph of the known example, omitting all
contacts at its three ordinary pairs. The search must recover
a unique surviving graph. Checking all permutations and swaps of
those three pairs identifies the original graph.

| r | c | Initial graphs | Conflict nodes | Quadrant tests | Interval tests |
|---:|---:|---:|---:|---:|---:|
| 5 | 1 | 186 | 39,556 | 110 | 0 |
| 5 | 0 | 25 | 194,485 | 4,823 | 0 |
| 4 | 3 | 3,483 | 5,013 | 2 | 0 |
| 4 | 2 | 6,829 | 107,766 | 1,271 | 26 |
| 4 | 1 | 1,307 | 12,315,276 | 158,481 | 7,066 |
| 4 | 0 | 78 | 73,651,973 | 2,344,169 | 23,737 |
| 3 | 3 | 259,632 | 459,678 | 695 | 8 |
| 3 | 2 | 152,030 | 7,619,595 | 50,283 | 717 |
| 3 | 1 | 12,584 | 444,166,793 | 2,875,149 | 91,508 |

Every interval test excludes its graph. Initial graph counts refer
to the graphs covering R, including those rejected immediately.
The conflict node counts depend on the ordering of tied choices.
