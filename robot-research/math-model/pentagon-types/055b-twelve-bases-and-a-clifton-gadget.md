# At twelve bases a pentagon cut requires a Clifton gadget

**Theorem, computer-assisted.** Let G be the full perpendicularity
graph of a ray-critical uncolourable family of distinct real rays
in dimension three, imposing all orthogonal triples. Suppose there
are exactly **twelve bases**. If deleting a pentagon C disconnects
G, there are exactly two components. Restoring C gives sides with
**two and ten bases**. Write x,y for two nonconsecutive vertices
of C. After naming them suitably, the following properties hold.

* The ten-base side forces **both x and y to one**.
* The other side contains a Clifton gadget on x,y. In particular
  |x·y| ≤ 1/3 for unit representatives. The small component consists
  of either six vertices of this gadget, or four with two more
  gadget vertices on C.

There is no bound on the number of rays. The theorem leaves open
whether the remaining type can occur.

A separate conclusion holds in any square-free graph with a
pentagon and **at most three triangles**, using exactly-one on
each triangle and at-most-one on each edge. Among the eleven
independent rows on C, the empty row extends. At most one singleton
and at most one pair fail to extend. If both such rows fail, the
pair contains the singleton.

## 1. Three bases against nine

Use the notation of [055](055-pentagon-deletions-at-eleven-bases.md).
Each component off C needs at least two bases on restoring C,
by 055 §3. Every pentagon row extending to one side must fail on
the other. With three bases on one side, all rows failing on it
have a common selected vertex by the separate conclusion above.
Thus the nine-base side forces a one. This requires at least ten
bases, as shown in 055 §3. The finite verification of the separate
conclusion is given below.

## 2. Four, five or six bases on the smaller side

Write A for the smaller side with b bases, B for the other. Each
cycle vertex has total multiplicity between one and three by
criticality and [027c](../zero-arcs/027c-nine-required.md).
Both sides have at most eight bases, so each permits each specified
cycle vertex to receive one. By 055 §5, A permits at least one
singleton, and so does B if b = 6. If B has a cycle vertex outside
all of its bases, it also permits a singleton. Indeed select that
vertex, dropping it if the row is a pair.

We repeat the angular test of 055 §§1,4, with twelve bases and the
preceding conditions. For each b, store the following data up to
rotation and reversal of C.

* The five multiplicities of vertices of C in bases on A.
* The five flags indicating which edges of C lie in bases on A.
* The **exact** mask F of nonempty rows forbidden on A.

The empty row is ignored in this test. The bits of F in positions
0 through 4 are the singletons in order. Positions 5+i represent
the pair {xᵢ₋₁,xᵢ₊₁} for i from 0 to 4. We need to check 187
masks with incidence data at b = 4 and 258 at b = 5. At b = 6
none survive.

**An extra condition when b = 5.** Suppose F consists of just
three pair rows. Then each such pair **must extend over every
three of A's five bases**, still imposing all edges. Indeed B
permits no singleton. Its permitted pairs cover the five vertices,
so all three pairs are permitted, each having an endpoint x at
which the pair is the unique permitted row. Every vertex lies in
a base on B since B permits no singleton. Thus for the other
endpoint y, the unique-row inequality of 055 §1 gives

    (x·y)² ≥ 1−f(7−r_B(x)) ≥ 1−49/64 = 15/64 > 1/5.

The three-base bound f(3) = 1/5 implies the claim. With the
two endpoints selected all other vertices of C are automatically
forbidden. The condition uses the exact mask, even though the
edge search below need only block the rows of F.

## 3. Checking the small sides

Run in this directory with Python 3.10 or later, assertions enabled
and a C++17 compiler.

    set -o pipefail
    g++ -std=c++17 -O3 contacts.cpp -o /tmp/pentagon-contacts
    python3 -B twelve.py | /tmp/pentagon-contacts

For one to three bases [twelve.py](twelve.py) uses no angles. It
tries all five edge flags and five multiplicities from zero to b
consistent with the b bases. Try to block the empty row, encoded
by bit 10, or any two distinct nonempty rows except a singleton
and a pair containing it. This proves the separate conclusion
once all tests pass. With zero bases every independent row extends
by giving all exterior vertices zero.

At four or five bases use §2, which calls the local bounds and
interval propagation from [angles.py](angles.py). At six bases
the script checks there were no surviving masks.

The rest of the check proceeds as follows.

1. Outside C discard all vertices in no base, which can be restored
   at zero. Construct the prescribed bases meeting C first, giving
   each exterior slot a fresh vertex. Two such slots cannot coincide.
   If a vertex has two neighbours on C, they must be consecutive by
   exclusion of squares, and the vertex completes that edge to its
   unique triangle. Two bases sharing an edge are likewise impossible.
2. Grow the remaining bases as in 055 §5, using any combination
   of fresh vertices and exterior vertices of current multiplicity
   less than three. Retain the graphs with no square or unlisted
   triangle, using [bases.py](bases.py). To identify repeated
   partial incidences keep C fixed. Sort the bases by their
   intersections with C. Over all ways of ordering ties minimise
   the sorted multiset of exterior incidence masks in the bases.
   Equality gives a bijection of vertices preserving the bases
   and C.
3. For each vertex outside C with no contact yet to C,
   [contacts.cpp](contacts.cpp) chooses either no contact or
   a single contact with one of its five vertices. No other contact
   is possible by step 1. Vertices of equal incidence masks are
   interchangeable, so sort their choices. Also sort the lists of
   choices on whole bases consisting of three private exterior
   vertices.
4. At every edge addition exclude edges on paths of length at
   most three, which would repeat an edge, add a triangle or make
   a square. Once all contacts with C are fixed, only add further
   edges between exterior vertices. At b = 4,5 only, prune if
   some exterior vertex can no longer reach degree three.
5. Seek an independent selection extending a row to be blocked
   while meeting all bases. Minimise within it the number of
   possible further edges. As in 055 §5, if this number is zero
   the branch is closed. Otherwise branch on the first new edge
   in that selection. If no such selection exists we have an
   obstruction. In the special case of §2 discard the obstruction
   if any of the three pairs is already impossible on some three
   bases. This impossibility persists on adding edges.

| Bases | Masks with incidence data | Inputs | Contact assignments | Search nodes | Largest input by nodes | Failures |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 49 | 49 | 119 | 119 | 11 | 0 |
| 2 | 247 | 296 | 2,039 | 2,237 | 116 | 0 |
| 3 | 889 | 1,516 | 34,575 | 45,494 | 1,967 | 0 |
| 4 | 187 | 749 | 82,561 | 149,816 | 26,643 | 0 |
| 5 | 258 | 2,572 | 3,134,270 | 16,709,564 | 2,600,548 | 0 |

## 4. The only possible split

All splits must now be 2 + 10. This implies exactly two components.
Otherwise separating one component at a time forces every component
to have two bases, since any other two components need at least
four together. Grouping two of the components contradicts the
exclusion of 4 + 8.

By 055 §3, the two bases U,V on the small side are disjoint and
there is one perpendicular pair uv between them. The base V is
disjoint from C, v misses C, and the other two vertices of V
have contacts to distinct nonconsecutive vertices x,y on C.
Only the row selecting x,y can fail. The ten-base side therefore
forces x,y to one.

If U misses C then each of its two other vertices must likewise
contact one of x,y, or choosing it with v permits that row.
The two contacts are distinct. If U meets C then it completes
an edge of C. Neither endpoint can be x or y, since that would
also permit the row by choosing v. The edge must therefore be
the unique edge of C disjoint from x,y, whose endpoints contact
x and y respectively.

In either case selecting x,y forces u,v in the two bases, and
u,v are perpendicular. This is the eight-ray Clifton gadget.
The overlap bound follows from f(2) = 1/9. In the four-vertex
case the two other gadget vertices on C may also have neighbours
on the ten-base side. The conclusion therefore does not assume
that x and y alone separate the graph.
