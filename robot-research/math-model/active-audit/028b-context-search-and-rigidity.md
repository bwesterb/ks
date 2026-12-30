# The 15-ray proof is unique even over the complex numbers

**Theorem, computer-assisted.** The minimum number of rays in a
three-dimensional GHZ proof is 15 over both ℂ and ℝ. Equality determines
the rays, the proof state as a ray, and the family of distinct contexts
up to relabelling and a global unitary transformation. In the real
case an orthogonal transformation suffices. All the coordinates can be
made real. The proof uses seven triples, four pairs, and one additional
orthogonal pair. Each of these twelve constraints is necessary, in the
sense specified below.

Here a GHZ proof has the meaning of
[Bu, Wu and Xu, Definition 2](https://arxiv.org/pdf/2612.27917#page=2).
A context consists of mutually orthogonal rays and its span must contain
the common state. The proof requires that no independent set of rays
meets every specified context. The state is specified separately. Bu,
Wu and Xu give the lower bound 14 in dimension three. The example
below uses the same labels as the [20-ray forced zero](../../experiments/minimal/set20.json)
of [round 21](../../notebook/21-the-covering-conjecture.md).

The search here starts with the contexts. Its programs are independent
of the graph generation and interval code used for the other proof
of the 15-ray bound. Both methods use the same geometric identities.
The rigidity argument is by hand once the graph is given.

## Running the checks

Use a C++20 compiler and standard Python 3, with assertions enabled.
Run in this directory.

    g++ -O3 -std=c++20 classify.cpp -o /tmp/context-search
    /tmp/context-search > /tmp/context-output
    python3 -B witness.py /tmp/context-output

[The classifier](classify.cpp) uses neither an input list nor an
external library. [The witness check](witness.py) constructs exact
coordinates and verifies the single survivor. GCC and Clang with
undefined-behaviour checks gave the same table here. These are
reproducible finite computations, pending formal verification.

| Rays | Bare patterns | Nodes | Minimal covers | Geometry tests | Survivors |
|---:|---:|---:|---:|---:|---:|
| 3–10 | 202 | 1,597 | 0 | 0 | 0 |
| 11 | 261 | 3,786 | 4 | 4 | 0 |
| 12 | 748 | 35,083 | 144 | 108 | 0 |
| 13 | 2,280 | 155,833 | 3,001 | 1,867 | 0 |
| 14 | 8,131 | 1,534,959 | 40,551 | 15,997 | 0 |
| 15 | 32,500 | 11,981,935 | 699,647 | 226,092 | 1 |
| Total | 44,122 | 13,713,193 | 743,347 | 244,068 | 1 |

A node is one visit in the search for extra pairs. The last three
columns count labelled objects after some symmetry pruning. They
can count several labellings of the same graph.

## Reductions for a minimum proof

Fix a proof with the least number n of rays, and let v be the state.
Every listed ray is active, meaning neither equal nor perpendicular
to v. Indeed, delete all rays perpendicular to v, shrinking their
contexts accordingly. Each resulting context still spans v. If v
itself occurs, delete it and drop all its incident contexts. Any
colouring after these operations extends by assigning 0 to deleted
perpendiculars and 1 to v when present. Likewise every ray must occur
in at least one context, since an unused ray can be assigned 0.
With fewer than three rays a contradiction is impossible.

Each context is now a pair or a triple. The pairs form a matching.
Given one endpoint x, its mate has to be the nonzero projection
of v onto x's perpendicular plane, since v lies in their span.
No active ray can be perpendicular to both members of such a pair.

Add every triple of mutually orthogonal active rays. Retain all these
triples, then delete pair requirements as long as uncolourability
persists. The pair family is now deletion-minimal and every ray must
still be covered. Removing any one vertex with its incident contexts
must leave a colouring by minimality of n.

The full orthogonality graph has no square. Two distinct rays have
only one possible shared perpendicular in dimension three. Keep
the edges within the retained contexts, called mandatory edges.
Delete other edges until no further deletion is possible while
keeping the contradiction. These deletions preserve colourability
upon removal of a vertex or of a retained pair requirement. The
remaining extra edges belong to no triangle because every triangle
of the original graph was made mandatory. The graph with these
deletions is a subgraph to which the original coordinates still apply.

## Generating bare patterns

For each n up to 15 and k up to ⌊n/2⌋, start with k disjoint pairs
numbered (0,1), (2,3), and so forth, and n−2k isolated vertices.
Add a triangle whenever the three old distances are at least four,
allowing infinite distance. Visit the pattern as soon as every
vertex is covered and also continue growing triangles.

In any target graph the triangles can be inserted in arbitrary
order. None of their edges is already present, since two triangles
sharing an edge give a square and a required pair lies in no
triangle. An old path of length two between two new corners makes
a square through the third new corner, and a path of length three
makes a square directly. Conversely a square using new edges would
have one or two consecutive new edges, giving one of these paths.
The distance test also prevents any unplanned triangle.

The duplicate key is a relabelling of the mandatory graph. It
encodes its components in sorted order. Within a component, refine
ordered cells by vectors of neighbour counts. Split any remaining
ties by trying individual vertices, skipping twins, and take the
least resulting adjacency array. Equal keys therefore imply an
isomorphism. The family of contexts is recoverable from the graph,
as the nontriangle edges are exactly the pairs.

## Choosing the extra edges

For a fixed pattern, a selectable extra edge must have old distance
at least four. A shorter path would make a square or a new triangle.
List the independent transversals of the mandatory graph by choosing
an unblocked member of the first unmet context. Each resulting set
gives a row of all selectable extra edges with both endpoints in
that set. A row is hit when at least one such edge is added. Every
vertex belongs to a context, so no additional vertices can be needed
after the last context is met. Hitting every row is equivalent to
preventing every colouring.

Search by branching on an unhit row with the fewest remaining
options. Each branch uses its first selected edge in the row, so
later branches exclude that edge. On adding xy, remove every option
that would make a triangle or square with xy. The other edge in a
square either joins a neighbour of x to one of y, or joins x or y
to a vertex at distance two from the other endpoint. A selected
edge that no longer hits any row by itself is redundant forever.
These rules retain all inclusion-minimal covers up to the following
two tests.

* Among equivalent covers it suffices to keep the lexicographically
  largest selection vector. The program tries some transpositions,
  extending a swap of paired vertices to their mates, and checks
  the resulting permutations on the mandatory graph. It rejects a
  branch only on a strict loss before any undecided comparison.
* On the paired vertices put an arrow i → j for j ≠ i perpendicular
  to the mate of i. The squared overlap with v strictly decreases
  along the arrow, by Bessel's inequality and the uniqueness of
  that mate's partner. Thus the arrows have no directed cycle.
  This is [004](../review/004-research-map.md) with direction reversed.

When all rows are hit, check that deleting each vertex or each
pair requirement separately restores colourability. A deleted
vertex is unavailable, its neighbours remain available, and every
context through it is omitted. For a deleted pair requirement only
the requirement is dropped, retaining the orthogonal edge.

## Geometry with small integers

Add a formal vertex h for the normal to each pair, adjacent to the
two endpoints and to v. The separate normals may coincide in a
placement. All the following tests remain necessary with coincidences.

For unit representatives let p(i,j) = |⟨i,j⟩|². It vanishes on edges.
For a fixed row the entries at any orthogonal pair sum to at most
one, and those at an orthogonal triple sum to exactly one. For a
path a–b–c–d on four different labels,

    p(a,d) = (1−p(a,c))(1−p(b,d)).

In a frame starting with b,c, the inner product of a and d receives
a contribution only from the third coordinate. This also proves the
formula over ℂ.

For an entry x keep upper bounds U(x) and U(1−x) in [0,1], each
rounded up to a multiple of 1/16384. Start with one except at known
zero entries. Tighten these bounds using the following implications,
including exchanges of variables.

* From x+y ≤ 1 use x ≤ 1−y.
* From x+y+z = 1 use 1−x = y+z and x = (1−y)+(1−z)−1.
* From z = xy use the products of the two lower and two upper
  endpoints. For a positive denominator use x ≥ lower(z)/upper(y)
  and x ≤ upper(z)/lower(y). Also z ≤ y.

A negative interval width, or an incompatible sum or product, rules
out the box. Exact integer floor and ceiling suffice. The largest
products are at most 16384². Stop any propagation run after forty
passes or at stability. Stopping early only weakens the test.

For each nontrivial interval split it at the grid midpoint rounded
down and propagate both halves. If one fails, retain the other. If
both remain, the componentwise maximum of the two upper-bound arrays
still contains all solutions. If both fail, the whole graph is
excluded. Two sweeps in reverse variable order suffice.

## The graph that remains

The survivor's first fifteen vertices in the program's order correspond
to the following labels in the geometric proof.

    6 13 5 9 14 16 7 3 1 4 11 0 2 12 17

The normal labels in pair order are 15,10,18,8. The state is 19.
Thus the active contexts and their only additional edge are

    triples   012   034   156   (2,11,12)   (4,13,14)
              (7,9,11)   (12,16,17)
    pairs     (3,7)   (5,9)   (6,13)   (14,16)
    extra     (3,17).

The checker counts the independent sets if one context at a time
is omitted while retaining all orthogonalities. Each count is
positive. If only (3,17) is omitted there is exactly one assignment
meeting all contexts. This shows irredundancy in the stated sense.

## Geometric rigidity

Take the triple 0,1,2 as the coordinate axes in that order. Write
ray i for a representative, without requiring unit length. By
choosing the phases of the axes and scaling representatives, put

    3  = (0,1,a),    5 = (b,0,1),    11 = (1,c,0),

with a,b positive real and c nonzero complex. These coordinate
choices exclude no case, since each ray is distinct from the axes.
Then 7 and 9 are perpendicular to 11 and respectively to 3 and 5,
so we can use

    7 = (a conjugate(c),−a,1),    9 = (−conjugate(c),1,b conjugate(c)).

Orthogonality of 7 and 9 gives b conjugate(c) = a(1+|c|²).
Thus c too is positive real. All further constructions are real
cross products, even if the original representation was complex.
The next vectors follow by perpendicularity to two known rays each.

    4  = (0,−a,1)              6  = (1,0,−b)
    12 = (−c,1,0)              13 = (ab,1,a)
    14 = (1+a²,−ab,−a²b)       17 = (a,ac,−c)
    16 = (1,c,b)

Here 17 uses the extra edge to 3, and 16 is perpendicular to 12
and 17 using bc=a(1+c²). The pair normals are determined too.

    8  = (1+a²,a²c,−ac)
    10 = (1,c(1+b²),−b)
    15 = (b,−a(1+b²),1)
    18 = 14 × 16

The cross product of 10 and 15 is −(1+b²) times

    19 = (ab−c,1,a+bc),

which therefore represents the state. Perpendicularity to 8 requires

    0 = c (8 · 19) = (a²−c²)(1+a²(1+c²)).

Consequently a=c and b=1+a². The remaining constraint 14 ⟂ 16 gives

    0 = 1−a²(c²+b²) = (1+a²)(1−2a²−a⁴).

Hence a=c=√(√2−1). All coordinates are fixed. In particular no
assumption that the formal normals are distinct was needed.

The witness program constructs the vectors by cross products in
ℤ[a] with a⁴=1−2a². The four coefficients are exact since a has
degree four. Indeed a²=√2−1 has negative norm in ℚ(√2), so cannot
be a square there. All twenty lines are distinct, the required
orthogonalities including 18 ⟂ 19 hold, and no new ones occur.
The active orthogonality graph is therefore the full one, even
though the search allowed deletion of extra edges. Every eligible
pair context is in the list. In particular (3,17) cannot be such
a context because 3 already has a mate. Since every listed context
is necessary, the original family includes all of them. This proves
uniqueness including the contexts, ignoring repetitions.
