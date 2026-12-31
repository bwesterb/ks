# No complete seven in a KS set through 31 rays

**Theorem, computer-assisted.** Every system of at most 31
distinct real rays in dimension three containing seven
pairwise disjoint bases in contact at all 21 basis pairs
is colourable. The colouring respects every perpendicular
pair and every geometric basis.

Thus in a KS family through 31 rays any seven bases have
at most **20 contacting pairs of disjoint bases**. The
result applies regardless of the total number of bases.
[056bp26](056bp26-five-by-adaptive-colours.md) had covered up to 16
geometric bases or up to 12 listed bases with further
triples allowed.

## 1. Old supports

Use the unique configuration Q of
[056bp23](056bp23-seven-with-all-contacts.md) on 21 rays.
Call the other rays outside. If uncolourable, minimize
their number n keeping Q. By 056bp26 at least six bases
must use outside rays. As in
[056bp35](056bp35-extreme-eights-through-thirty-one.md)
all n outside rays are covered by bases and have total
degree at least three. Here n ≤ 10.

The support of an outside ray consists of its perpendiculars
in Q. A support of size at least two determines one ray.
Let D be the set of all common normals to two old rays,
omitting normals already in Q. Call an outside ray an
anchor if its support contains an old perpendicular pair.
The [geometry calculation](seven_outside.py) uses the cubic
field of 056bp23 and gives these counts in D.

| Support size | Nonanchors | Anchors |
|---|---:|---:|
| 2 | 63 | 9 |
| 3 | 3 | 0 |

The perpendicularity graph on D has 15 edges and maximum
degree two. All nine anchors and all three rays with
three old supporters are isolated. Exactly three edges
have endpoints sharing an old supporter, and these form
a matching. The common normal of two anchors is either
old or has **empty** old support and sees exactly two
anchors. There are 30 anchor pairs of the latter kind.

The geometry calculation also verifies an order-three
permutation of Q induced by a similarity. Map the first
old basis to its image. The coordinates of one more ray,
all nonzero in the first basis, give the relative scales
of the three images by comparison with its proposed image.
Check that all squared lengths scale by the same factor
on the three axes, and that every old ray maps correctly.

## 2. Outside graphs

Write H for the exact graph of outside perpendicularities,
S for its anchors and M for the edges of H belonging to
bases with one old ray. Call these mixed edges. An anchor
completes exactly one old pair here. Thus

    number of bases using outside rays = |S| + |M| + triangles(H).

No mixed edge is in a triangle of H. A vertex at r mixed
edges needs r distinct old supporters, since two rays have
only one common normal. An anchor already uses both its
old supporters in its old pair, so cannot touch a mixed
edge. It may still lie in a triangle of H.

Use [outside_graphs.hpp](outside_graphs.hpp) for square-free
graphs on up to ten vertices, with triangles allowed. Add
a vertex of minimum degree d. Its neighbours must have no
common neighbour in pairs in the graph so far. It suffices
to try d ≤ 3. Indeed the d sets of other neighbours, one
set for each neighbour of a minimum-degree vertex, are
disjoint and each has size at least d−1. Thus d(d−1) ≤ n−1.

Generate the marked graphs in
[seven_outside.cpp](seven_outside.cpp). Keep every vertex
covered by an anchor, a mixed edge or a triangle. There
are no isolated vertices since anchors have only two old
neighbours. Use the following consequences of §1.

* Mixed degrees are at most three. At most three vertices
  can have mixed degree three.
* Every vertex of H of degree one or mixed degree at
  least two belongs to D. These vertices induce maximum
  degree at most two, and their mixed edges form a matching.
  Among them the vertices of mixed degree three are isolated.
* Anchors cannot see one another or any of the vertices
  forced into D above. Any vertex seeing two anchors
  sees no others, has no mixed edge and has degree at
  least three in H.

For an isomorphism key group first by degree. On a marked
graph group by membership of S, degree and mixed degree.
Choose each vertex of the first remaining cell as next,
refining the remaining cells by adjacency and mixed
adjacency to the chosen vertex. Identical rows within a cell
are interchangeable. Record the least full graph description
over these choices. Equal keys exhibit an isomorphism.

| n | Square-free | No isolates | Marked |
|---|---:|---:|---:|
| 1 | 1 | 0 | 0 |
| 2 | 2 | 1 | 0 |
| 3 | 4 | 2 | 0 |
| 4 | 8 | 4 | 0 |
| 5 | 18 | 10 | 0 |
| 6 | 44 | 26 | 0 |
| 7 | 117 | 73 | 43 |
| 8 | 351 | 234 | 1,620 |
| 9 | 1,230 | 879 | 26,706 |
| 10 | 5,069 | 3,839 | 321,065 |

## 3. Assigning supports

[The checker](outside_supports.cpp) also works for other
fixed old families. For this calculation use the 24 old
colourings of [056bp24](056bp24-seven-and-three.md),
including all four transverse bases among the old rays.

Try empty and singleton supports and the supports from D.
Match anchor status, total degree at least three and the
old neighbours required by mixed edges plus two for an
anchor. At any vertex of smallest initial option count we
may use one representative per orbit of the isometry of
§1, applying it to the whole outside system.

* Require distinct fixed rays with exactly the specified
  adjacency. Supports of vertices with a common outside
  neighbour must be disjoint.
* On an edge the supports intersect exactly for mixed
  edges. They cannot have perpendicular members across
  them, by the square rule.
* Suppose an edge joins a fixed ray p and a ray with
  singleton support {q}. If a neighbour of p in D also
  sees q, the unique common normal of p,q is already in
  D. This rules out the singleton.

Some singleton labels are temporarily hidden as in §5.
Ignore tests involving a hidden label when that label
would be needed. Every vertex of S, degree below two
or mixed degree at least two has to be fixed in D.
Before searching, require each option there to have
a compatible partner on every edge to another such
vertex. During search intersect the remaining options
with the compatibility conditions after every assignment.

### Coordinate propagation

Reduce the old coordinates and those of D in the integer
ring modulo 16007 at the root a = 2111 of
a³+a²−a−2. The old metric is diag(a,a,1). Start at the
assigned fixed vertices. Whenever an outside vertex has
two already determined neighbours, take the common normal
using the cross product of their images under the metric.
An assigned singleton supporter can serve as one of the
two neighbours. Skip a zero vector in the reduction.
A nonzero modular normal represents the reduction of an
actual vector forced by these perpendicularities.

Thus a nonzero modular dot product rules out any required
perpendicularity. In particular an unassigned vertex can
keep only supports contained in the old neighbours still
possible in the reduction. On a mixed edge at least one
old neighbour must be possible even for a hidden label.
These checks require no field hypothesis on the remaining
unforced outside rays.

## 4. Colouring during search

Try independent outside sets I hitting all triangles of H.
Among old colours require these three properties.

1. For a selected outside vertex all members of its support
   have old colour zero.
2. At every omitted anchor each old perpendicular pair in
   its support has a selected member.
3. At every mixed edge missed by I the common old supporter
   is selected.

Any success gives a colouring. These tests are intersections
of masks of old colours. At a partial support assignment
try I contained in the assigned set when all anchors are
assigned and every mixed edge has an assigned endpoint.
In test 3 with only one assigned endpoint, require **all**
its old neighbours to be selected. Success now works for
every completion.

There is also a test one step ahead. Include one unassigned
vertex x in the assigned set for this test and require x in I.
Now every mixed edge at x is already hit. Only property 1
at x depends on its proposed support. Take the union of
old colours that pass the other tests over all these I.
Every support at x that avoids at least one of those
colours gives a successful extension. Drop it from the search.

## 5. Hiding a singleton on a mixed edge

Suppose x has exactly one old neighbour q and one mixed
edge xy, and lies in no outside triangle. The only required
basis containing x is (x,y,q). We may group **all** its
singleton options into one symbol without disclosing q.
In the tests above, require xy to be hit outside and let
x be selected regardless of the old colour. If q is one,
drop x whenever it was selected. This preserves its sole
basis. A selected y with known support would already force
q to zero. If both endpoints hide their labels, drop
whichever was selected when q is one.

Thus any successful test is sufficient regardless of the
hidden labels. In a remaining full assignment expand them
all, trying all ordinary singleton options again with the
geometric filters and the usual colour checks. This includes
every actual realisation that could still fail to colour.

## 6. Verification

Run in this directory with assertions enabled and GNU C++20.

    set -o pipefail
    g++ -std=c++20 -O3 -march=native seven_outside.cpp -o /tmp/ks-seven-outside
    g++ -std=c++20 -O3 -march=native outside_supports.cpp -o /tmp/ks-old-supports
    python3 -B seven_outside.py > /tmp/ks-seven-old
    /tmp/ks-seven-outside > /tmp/ks-seven-types
    cat /tmp/ks-seven-old /tmp/ks-seven-types | /tmp/ks-old-supports

The last stage prints the following counts, then CPU time.

| Quantity | Count |
|---|---:|
| Marked outside graphs | 349,434 |
| Support search nodes | 294,094,322 |
| Calls to the assigned-set colour test | 289,199,984 |
| Successes of that test | 15,989,524 |
| Full assignments reaching the interval test | 72 |
| Needing a deeper test | 0 |
| Unresolved | **0** |

For each full assignment still awaiting a colour, restore
the whole graph consisting of Q, H and all edges to old
supporters. At this step there are no hidden labels left.
All 72 such graphs are impossible by
[squared-cosine intervals](../squared_intervals.hpp)
at depth one. This test permits additional perpendicularities
and coincidences of nonadjacent lines. It only uses the
displayed perpendicularities as necessary conditions.
In one run the support search took about 271 CPU seconds.
