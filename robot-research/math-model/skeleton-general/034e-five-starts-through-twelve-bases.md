# Five starting rays through twelve bases

**Theorem.** In any real ray-critical KS system with at most 30 rays
and at most 12 bases, **every** base B together with at most **five**
more rays generates the whole system. The starts can be taken interior
to B. Count all geometric pairs and bases. Arbitrary multiplicities
are allowed.

Use the graph closure of [034](034-seven-starting-rays.md), adjoining
any vertex with two known neighbours. We improve
[034b](034b-six-starting-rays.md) by choosing a start with *largest*
immediate closure. This bounds the density of a large fort that would
otherwise appear late in the construction. All the graph arguments
work over either field. The angular exclusion at the end uses ℝ.

## Greedy steps

Begin with B, already closed since there is no 4-cycle. An unknown
vertex has either one known neighbour (boundary) or none (interior
to the current known set). We call the latter **deep**, reserving
interior for coordinates in B.

While there is a deep vertex, choose one that adds the most vertices
when started, including itself and taking full closure. In a tie prefer
a choice completing a base if there is one. Call the added vertices
a block. The choices in 034b show that some deep start adds at least
three vertices and completes a base. So every block has size at
least three and every size-three block completes a base. All these
blocks are connected, since every vertex added after the start has
at least one neighbour earlier in the block.

In a component of the unknown graph containing a deep vertex, the
same upper bound on the number added applies even to **boundary**
starts. A boundary start fills its component in the graph induced
by the boundary. That component has a deep neighbour, and starting
the neighbour fills the same boundary component.

Once all unknown vertices are boundary, each remaining component
requires just one start. Call these the terminal blocks. Each has
minimum internal degree two by minimum degree three. Its start
can be interior by 034. Let p count blocks before the terminal
ones and let r count terminal blocks of size three. Here p ≥ 1
by the plane-ray description in [033](../frame-skeleton/033-frame-forest.md).
The r triples use 3r private vertices of degree three.

## A small step just before a large block

Consider a block D of size d > 3, with d−j contacts to the preceding
closed set, j = 0 or 1. Each contact comes at a different vertex of
D. For j = 0, D is terminal. Take the last earlier block C supplying
a contact to D. This means the last contact before D is started.
If j = 0 such a C exists after B, since otherwise D consists of
plane rays of B, with internal degree at most one.

**Claim.** If C has size three, the number e of internal edges in D
is at most 3d/2 for j = 0 and at most 20 for (d,j) = (12,1).

Immediately before C, split D as follows.

* X consists of the x vertices receiving their contact from C.
* Y consists of the y vertices with a contact already known then.
* If j = 1 there is one other vertex z, which has no contact
  even by the time D is started.

Thus x+y = d−j. At this earlier time C and D are in one unknown
component, with X and z deep. A single start there adds at most
three vertices. Every component induced by Y therefore has at most
two vertices. Indeed by connectedness of D it has a neighbour in
X or z, and starting that neighbour fills the whole component.
Write l for the number of isolated vertices of Y. Each vertex of
X or z has at most two neighbours in Y.

Label each member of X by its neighbour in C. Within one label
the edges are a matching, by absence of 4-cycles. A vertex of Y
or z sees at most one vertex of each label, for the same reason.
Two labels adjacent in C have no edges between them.

**C a triangle.** There is at least one boundary vertex in C,
since a deep start with no boundary contact in its block could
add no second vertex. Let a count members of X whose label was
boundary. Starting such a member also activates its label, so it
can touch at most one member of Y and cannot touch a paired member.
Consequently the number of edges between X and Y is at most

    min(2x−a, 2y+l) ≤ x+y+(l−a)/2.

Here a paired member of Y can see only the at most two deep labels,
and an isolated member can see all three. Within X and Y there are
at most (x+y−l)/2 edges in total. This gives

    e ≤ 3(x+y)/2 − a/2 + j(4 + [a>0]).

Indeed z, if present, sees at most two members of Y and at most
2+[a>0] labels. This proves the terminal estimate. At d = 12 and
j = 1 the only possibility for e ≥ 21 is a = 1. But in this
case the sole member carrying a boundary label cannot be matched
inside X, saving another half edge.

**C a path u,v,w in that order.** Its two edges and its contacts
to the preceding set must supply at least four edges for the two
closure steps after its start. So it has two boundary vertices.
Since C completes a base, these are adjacent. Take them to be u,v.
Starting any member of X labelled u or v activates both u and v,
so no such member can touch Y. Thus there are at most y edges
from X to Y. The only possible edges within X beyond the same-label
matching run between labels u and w, and these form a matching too.
If there are b vertices labelled w, this gives

    e ≤ (x+y)/2 + (x−b) + y + 5j.

For j = 0 this suffices. For d = 12 and j = 1 it suffices as
soon as b ≥ 1. When b = 0 both kinds of cross edges are absent.
This proves the claim.

## Counting edges

Suppose there are k ≥ 6 blocks. Then n ≥ 21 and
Σ(d−3) = n−3−3k ≤ 9, so d ≤ 12. Let f(d) be the maximum edge
count without 4-cycles from the small table of 034b, and put
δ(d) = f(d)−d. Counting internal edges and contacts to earlier
blocks as in 034b gives

    M ≤ 2n−4−p + Σδ(d).

Each nonterminal block has at most d−1 earlier contacts, accounting
for p. The first block saves one more edge, since otherwise all
but one of its vertices lie in planes of B, whose induced graph
is a matching.

We have p+r ≥ number of blocks of size three or four. Indeed there
is no terminal block of size four by its internal minimum degree.
We improve the resulting bound in just two partitions.

* **12,3,3,3,3,3.** Save two more units. A terminal 12 has at most
  18 internal edges by the claim, saving three against f(12) = 21.
  A nonterminal 12 contributes one more to p+r. Unless first, it
  saves a further edge either from at most ten contacts or from
  the claim for j = 1. In that case with eleven contacts and no
  supplying C after B, its eleven plane vertices would themselves
  force a saving by the matching property. If first, it must save
  a second edge beyond the usual first-block saving. Nine contacts
  or fewer suffice. At ten or eleven contacts, those plane vertices
  induce a matching, and the at most two remaining vertices have at
  most one common plane neighbour. Thus at ten contacts, for instance,
  e ≤ 5+11+1 = 17.
* **10,5,3,3,3,3.** Save one unit. If either larger block is
  nonterminal this follows from p+r. Otherwise the claim bounds
  the internal edges on the ten by 15, one below f(10).

This gives M ≤ 2n−L+r with the following table, obtained by
partitioning n−3 into k ≥ 6 parts of size at least three.

| n | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| L | 10 | 10 | 8 | 8 | 6 | 6 | 4 | 3 | 2 | 2 |

This table uses no bound on T. For n ≤ 26 all blocks have d ≤ 8
so complete at most d−2 bases by 034b. Thus T ≤ n−14 then.

## Angular exclusion

Use the estimates of 034b in units of A = 0.0155524. Write
w = 3T−n, s for the number of shared rays and W for the number
of pairs of shared mates. Here w ≤ 10. Put

    Q = 2(2n−L+r−3T + f(w)),     D = Q−6T+3r,     C = 0.0039710.

Then Σq ≤ Q in the notation of 034b, since W ≤ f(s) ≤ f(w).
The following two upper bounds each apply to the total charge.

    Q + 2(C/A)(2w−f(w)),
    6T−3r + 0.31 max(0,D).

The first is (1) of 034b. For the second, pay exactly one unit
of allowance for each of the 3r private vertices in the terminal
triangles. For the remaining vertices the sum of multiplicities
is 3T−3r and the sum of q is at most Q−3r. Apply the tangent at
two in 034b, discarding any negative slope contribution.

Taking the smaller bound excludes all rows except T = 12, r = 2
and n = 29 or 30. Here Q = 62, D = −4 and 2w−f(w) = 5.
At multiplicities one and two, use the refined local bounds of
034b on the remaining vertices, again paying one per vertex of
the two terminal triangles. This gives at most

    66 − 4·0.705 + 10·0.109 = 64.27.

The coefficient of W in this calculation is positive, so taking
W = f(w) is safe. If some multiplicity exceeds two, use (2) of
034b with s ≤ w−1 and W ≤ f(s). At a ray of multiplicity k ≥ 3,
the term (2k−z)C was added gratuitously. Here z ≤ s−1, so at
least (7−s)C can be removed. The resulting bound is smaller still.
Finally 64.27 A < 1, contrary to uncolourability.

Run `python3 -B check_six.py` for the graph table and directed
angular inequalities and `python3 -B check_five.py` for the
partitions and integer arithmetic of this note. Neither check
uses a library of forbidden KS graphs or any candidate data.
