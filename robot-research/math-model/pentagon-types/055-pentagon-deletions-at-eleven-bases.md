# At eleven bases a pentagon cannot separate the graph

**Theorem, computer-assisted.** Let G be the full perpendicularity
graph of a ray-critical uncolourable family of distinct real rays
in dimension three. Impose every perpendicular pair and every
orthogonal triple. If there are exactly **eleven bases**, deleting
the five vertices of any pentagon leaves a connected graph.
There is no bound on the number of rays.

Two other results apply at arbitrary base counts.

* Suppose x occurs in T−9 bases, where T counts all bases.
  If a pentagon through x has its opposite edge in a base, its
  deletion leaves a connected graph.
* In any real ray graph with **at most six bases**, any specified
  pentagon has a colouring selecting **exactly one** of its
  vertices. This part does not assume criticality.

The proof uses the [type of a boundary](../../../paper/main.tex#L649).
For a pentagon record which of its eleven independent subsets
extend to a colouring of each side. The geometry supplies inequalities
for ten of these rows, including a strong one when prescribing a
single vertex leaves a unique row.

## 1. Three rows at a time

A pentagon C has no chord by exclusion of four-cycles. Write its
vertices as x₀,…,x₄, with indices modulo five. Suppose G−C has
at least two components. Partition them into two nonempty groups
and put C back on each side. All bases lie on one side or the
other and are counted just once, since C contains no base.
The two types must be disjoint or the two colourings can be joined.

Fix x = xᵢ. Write y = xᵢ₋₂ and z = xᵢ₊₂. They are perpendicular.
Let w be their common perpendicular whether present or absent.
Once x has been selected there are just three possible rows,
which we place in correspondence with an orthonormal triple.

| Selected on C | Corresponding ray u | c(x,u) = (x·u)² |
|---|---|---|
| x,y | y | tᵢ₋₁ |
| x only | w | 1−tᵢ₋₁−tᵢ₊₁ |
| x,z | z | tᵢ₊₁ |

Here tᵢ = (xᵢ₋₁·xᵢ₊₁)², using unit representatives. All three
squared overlaps are strictly between zero and one. In particular
x cannot be in the span of y,z, since then the common perpendicular
of x,y on the pentagon would also be perpendicular to z, giving
a chord. As in [052d](../odd-holes/052d-two-holes-from-a-pentagon.md),

    tᵢ = (1−tᵢ₋₂)(1−tᵢ₊₂).                                         (1)

Use the squared-overlap caps f(m) of
[027h §2](../zero-arcs/027h-nine-context-cuts.md), with the trivial
cap 1 thereafter. If there is no independent selection containing
two prescribed rays and meeting m listed triples, then their squared
overlap is at most f(m).

| m | 0,1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | ≥9 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| f(m) | 0 | 1/9 | 1/5 | .558² | .69² | 49/64 | (31/33)² | (1599/1600)² | 1 |

On one side let b count its bases, r(v) their multiplicity at v,
k = b−r(x), and e indicate that the edge yz belongs to a base
on that side.

**Missing row.** If the row corresponding to u is absent then

    c(x,u) ≤ f(k−r(u)).                                             (2)

Prescribing x,u automatically gives this row, including when u = w
is auxiliary. The selected rays meet all bases through either
of them, with no double counting. For w it suffices to replace
r(w) by its lower bound e.

**Unique row.** If the row corresponding to u is the only one
available with x selected then

    1−c(x,u) ≤ f(k + [u=w and e=0]).                              (3)

Indeed with x selected the side forces u to one for u = y,z.
For u = w add the base yzw if necessary. With x selected,
y and z must then be zero, so w must be one. Now prescribe x and
the ray of the projection of x onto u⊥. Their squared overlap is
1−c(x,u), but the projection precludes u. Apply the same two-ray
bound to this prescription, omitting all bases through x. The
auxiliary triple, when used, costs just one. All new perpendicular
pairs can be imposed since they only strengthen the obstruction.

Also, if the side permits the row x,y but y belongs to none of
its bases, it permits the singleton x by deselecting y. The same
holds for z.

## 2. A vertex occurring in T−9 bases

In a ray-critical graph every vertex lies in a base and has degree
at least three. Otherwise after deletion it can be restored,
at zero if it is in no base and by inspecting its two mates
at degree two.

On either side of a pentagon cut, at least one base avoids x.
Otherwise every vertex of that side off C lies in a base through x.
It can have no further neighbour off C since the neighbours of x
form a matching and isolated vertices. It cannot touch another
vertex of C outside its base either. A second contact with C must
complete an edge of C by uniqueness of the common perpendicular,
so this would already be its base through x. This contradicts
minimum degree three.

If x occurs T−9 times, the two sides' values k,k′ therefore
satisfy k+k′ = 9 and both are positive. Each side permits at
least one row with x, by
[027c](../zero-arcs/027c-nine-required.md). As the types are
disjoint, one of the sides permits just one such row.

If this is a pair row, (3) on that side and (2) on the other
give 1 ≤ f(k)+f(k′), impossible by the table. For a singleton
the same argument works if the edge yz is in a base on the
singleton side. If the base is on the other side the inequality
is 1 ≤ f(k+1)+f(k′−1). Here k′−1 must be positive
since (2) bounds a strictly positive overlap. Both arguments
of f are therefore positive and sum to nine, again impossible.
This proves the first result for general T.


In fact when the opposite edge is in no base, the only possible
split at such an x places the singleton row on one side and
**both pair rows** on the other. If either side allowed just a
pair row we would have the first contradiction. On the side
with both pair rows, each of y,z must occur in a base, by the
deselection observation.

## 3. Sides with at most two bases

For any T, a side having just two bases in a ray-critical graph
can forbid **only one pair row**, and a side with one base cannot
occur. Here is a short argument.

Each vertex outside C has at most two neighbours on C and if
two it completes their edge to a base. A base disjoint from C
has at most two of its members adjacent to C. Otherwise the three
contacts would use three distinct pairwise nonadjacent vertices
on C. A shared neighbour would belong to the base, and consecutive
ones would give a square. These facts and minimum degree three
already rule out one base on a side.

Let U,V be the two bases on the side. If they meet, no further
edge can run between them away from the intersection, since in
the plane perpendicular to the shared vertex each member has its
unique mate. A base meeting C must then have both its exterior
members shared if it meets C once, or its sole exterior member
shared if it meets C twice. Indeed a private exterior member
cannot have a further contact on C without another base through it,
and it has no other source for its third neighbour. Thus the
only possibility with a base meeting C is a completion of an edge
which also occurs in the other base. That other base must be
disjoint from C. Its two other members would both have to contact
the vertex opposite the completed edge, impossible. If both bases
miss C, their two private members apiece must have contacts to C.
Their shared member therefore has no such contact and can be
chosen for every row, contrary to a cut.

Now suppose the two bases are disjoint. They have at most one
contact, since two contacts would force either a square or a
common vertex. A base meeting C once is impossible. Both exterior
members would need a further contact to the other base. If both
bases meet C twice, their two edge completions cannot be adjacent
by the square through two consecutive endpoints on C, again
impossible by degree. Thus say V is disjoint from C.

One member of V has no neighbour on C and needs the sole contact
to U. Each of the other two must have a neighbour on C, and only
one, since any second contact needs another base. Call the two
neighbours y,z. If either is unselected, use the corresponding
member of V. The base U can then be met too. If disjoint from C
it has a member with no contact to C. If completing an edge its
third member is determined by the row. Hence the only possibly
forbidden row selects both y,z, which must be nonconsecutive.
The other side would therefore force both to one.

Forcing even one ray to one requires at least ten bases. It
belongs to a base, else it could be deselected, and each of its
mates there is forced zero. By 027c at least nine bases miss
that mate. This rules out the two-base side at T = 11.

## 4. Checking the two types at eleven bases

The two sides have base counts b and 11−b with b = 3,4,5 after
exchanging sides if necessary. Every ray belongs to at most
two bases by 027c.

For each of the five cycle edges record whether its base is
absent, on the first side, or on the second. Use one representative
up to rotation and reversal. Split each cycle vertex's total
multiplicity of one or two between the two sides. On each side
the assigned multiplicity at a vertex must cover the incident
edge bases. The sum of the five multiplicities minus the number
of edge bases counts bases meeting C and cannot exceed the side's
total.

The [type checker](angles.py) applies §1 at each vertex x. Try
every **nonempty** subset of its three rows on each side, since
each has at most eight bases. Retain disjoint subsets satisfying
the deselection observation. Each squared overlap lies in [0,1].
Apply (2) and (3), dropping intervals with nonpositive upper
bound or whose three upper bounds cannot sum to at least one.
For each pair row, its status on the two sides must agree at
its two selected vertices. There are three possible statuses,
first side only, second side only or neither.

For each resulting candidate apply four rounds of interval
propagation. At each x use the three bounds and the sum one
to tighten the bounds on the two incident t values. Then use
(1) from both sides of each interval. Reject if a lower bound
exceeds its upper bound. The scale is ten million. Round the
table entries upward and the products in (1) outward by integer
division.

The result is particularly simple. **All five pair rows belong
to one side, all five singleton rows to the other.** There is
no condition on the empty row in the calculation. The side
with the pairs has **at most six bases**, and every cycle vertex
lies in one of them by deselection. The next section contradicts
the absence of a singleton on that side.

Run with standard Python and assertions enabled.

    python3 -B angles.py
    3 4037 606 []
    4 5815 267 [(4, 34)]
    5 6850 367 [(5, 93), (6, 30)]

The columns give b, the number of incidence patterns, the number
of candidate type pairs before propagation and finally the
surviving counts by number of bases on the pair side.

## 5. A singleton on at most six bases

Suppose now that a real ray graph with at most six bases contains
a pentagon C. If a cycle vertex x lies in no base, choose it by
027c. If the selection on C is a pair, drop x. This gives a
singleton in either case. Other vertices outside every base
and outside C can be discarded and restored at zero.

For a pentagon covered by the bases the conclusion holds even
for an abstract graph with no square and with all triangles imposed.
The following check has no multiplicity restriction.

* A covered pentagon needs at least three bases. For each b from
  three to six, [bases.py](bases.py) chooses the five edge flags
  and multiplicities from 1 to b−1, up to rotation and reversal.
  Each x misses a base since it cannot share one with an opposite
  vertex of C. Put in the bases of the flagged edges and the
  remaining bases through each cycle vertex. Give each a fresh
  vertex for every slot off C. These slots really are distinct.
  Two uses at one vertex violate uniqueness of a completion,
  and a vertex adjacent to two cycle vertices completes exactly
  that edge.
* Add the remaining bases disjoint from C one at a time, using
  any subset of at most three old vertices off C and fresh vertices
  for the other slots. Retain the graphs with no square, no two
  bases sharing two vertices and no unlisted triangle. This gives
  all possible incidences, allowing repeated outputs.
* The [edge checker](singletons.cpp) starts with the cycle edges
  and all base edges. A possible further edge requires distance
  at least four. A shorter path gives an unlisted triangle or
  a square. Initialise a symmetric mask of possible further
  edges and delete all such impossible entries after every addition.
* For each of the five choices of a singleton, forbid the rest
  of C and seek an independent transversal of the bases. Choose
  a remaining base with fewest available rays and try each, dropping
  all bases hit and forbidding all neighbours of the chosen ray.
  Minimise over all five choices the number of possible further
  edges within the selection. This cost can only increase as rays
  are chosen, so discard partial selections already no better
  than the current best.
* A cost of zero gives a permanent singleton extension. Otherwise
  any counterexample must add a pair within the chosen selection.
  Branch on the first such pair, excluding earlier pairs in later
  branches. A graph with no singleton extension for any of the five
  choices would be reported as a failure.

Reproduce with Python 3.10 or later and a C++17 compiler.

    g++ -O3 -std=c++17 singletons.cpp -o /tmp/pentagon-singletons
    python3 -B bases.py | /tmp/pentagon-singletons
    inputs 4746 failures 0 calls 199614 largest 124974

The last two counts are total search nodes and the largest number
on one input. This proves the singleton assertion, completing the
eleven-base proof.
