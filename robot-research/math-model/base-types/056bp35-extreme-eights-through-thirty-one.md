# No extreme eight in a KS set through 31 rays

Impose all perpendicular pairs and every geometric basis on
distinct real rays in dimension three. A contact across two
disjoint bases means a perpendicular pair with one member in
each basis. Count such ray pairs once across the whole family.

**Theorem, computer-assisted.** Every system of at most 31 rays
containing eight bases with 26 distinct contacts is colourable.

Thus among any eight bases in a KS family through that order
there are at most **25 distinct contacts**. By
[056bp29 §3](056bp29-two-extreme-eights.md), at 26 contacting
basis pairs the eight are either one of the two extremes
or have shared rays and at most **24** distinct contacts.

The argument extends the small-completion method of
[056ao4](056ao4-no-small-completion.md). The old rays in each
of the two extreme eights have many more common normals
perpendicular to one another than in that note. Here we
keep the outside graph and the old-pair completions as
separate data, propagate the possible old neighbourhoods,
then force the coordinates of the last few uncertain rays.

## 1. Old geometry and the outside graph

Use either of the two arrangements A,B of 056bp29. Write Q
for its 24 rays and call the other rays outside. Suppose the
system is uncolourable. Minimize the number n of outside rays
keeping Q. Each remaining outside ray must be covered by a
basis and have degree at least three. Otherwise restore it at
zero if uncovered, or at the value needed by its unique two
mates. By [056bp34](056bp34-four-after-eight.md), at least
**five** geometric bases have outside members. We have n ≤ 7.

The support of an outside ray is its set of perpendiculars in
Q. Each support with at least two members determines one ray.
Let D be the set of all common normals of two old rays, excluding
Q. Call a member of D an anchor if its support contains an
orthogonal pair. Enumerating all 276 pairs gives

| Support size | A nonanchor | A anchor | B nonanchor | B anchor |
|---|---:|---:|---:|---:|
| 2 | 70 | 16 | 73 | 15 |
| 3 | 6 | 1 | 5 | 2 |

There are no larger supports and each anchor completes exactly
one old pair. The graph on D has 61 edges in A and 38 in B.
In either case it has no triangle and no two anchors are
perpendicular. The [driver](eight_extensions.py) checks these
statements using the integer coordinates of 056bp29.

Write H for the outside graph, S for its subset of anchors and
M for the edges in bases with exactly one old member. Then

    number of outside bases = |S| + |M| + number of triangles of H.

Indeed M avoids edges on triangles, by uniqueness of the common
normal. This uniqueness also forbids squares in H. Every vertex
belongs to S, a triangle or an edge of M. Every isolated vertex
is an anchor with three old neighbours.

Use these tests in generating H,S,M.

* S is independent. A vertex of M needs a distinct old neighbour
  for each incident edge of M. An anchor already uses two old
  neighbours in its old pair, so has degree at most one in M.
  Other vertices have degree at most three in M.
* An isolated vertex or an anchor incident with M is one
  of the at most two anchors with three old neighbours.
* Every anchor and every vertex of H with degree below two
  or with degree at least two in M belongs to D. These
  vertices cannot contain a triangle.

Generate square-free graphs by adjoining one vertex. Its new
neighbours have no common neighbour in pairs in the graph so
far. For an isomorphism key order vertices by degree, then by
their sorted lists of neighbour degrees. Minimize the adjacency
list over all orders within ties. For each graph try all sets
S and M as above, keeping only the least image of S under the
graph automorphisms, and similarly of M under those preserving
S. The resulting counts are

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Graphs | 1 | 2 | 4 | 8 | 18 | 44 | 117 |
| Types | 0 | 0 | 0 | 3 | 54 | 664 | 5,984 |

## 2. Supports and colours

The [search](eight_extensions.cpp) assigns supports with
the specified anchor status. Try the empty support, each
singleton and the supports from D. Require the total degree
to be at least three and the old neighbours needed for M and
anchor completion as above.

Assigned fixed rays must be distinct and have exactly the
specified adjacency. Supports of vertices with a common
outside neighbour must be disjoint by the square rule. On
an edge the two supports cannot have perpendicular members,
and they intersect exactly on edges of M. If an edge joins
a fixed ray p to a ray having singleton support {q}, the
common normal of p,q must lie outside Q and D. Intersect
each unassigned vertex's options with these conditions as
soon as a new support is chosen.

Use the 38 or 36 old colourings of
[056bp31](056bp31-prescribe-after-eight.md). For each
independent set I of H meeting its triangles test whether
some old colouring satisfies all three requirements.

1. For each member of I all members of its support are zero.
2. For each anchor outside I its old pair contains a one.
3. For each edge of M missed by I the common old neighbour
   is one.

Such a colouring extends with I. We can test partial assignments
as soon as S is assigned and each edge of M has an assigned
endpoint. Use only I consisting of assigned vertices. In test
3 with only one assigned endpoint, require **all** its old
neighbours to be one. Success then works for every completion
of the supports. No test on partial assignments is needed to
prove failure.

## 3. Recovering coordinates

On the last cases start with every ray in Q and each assigned
member of D. Repeatedly assign any remaining vertex with two
known neighbours to their common normal, checking distinctness,
old support and exact adjacency. All cases fail. In one case
an extra perpendicularity is forced and in the rest a required
perpendicularity fails. We can reject the extra perpendicularity
because the search enumerates the exact outside graph, with
any further edges treated in their own branches.

Run from this directory with assertions enabled.

    g++ -std=c++20 -O3 -march=native eight_extensions.cpp -o /tmp/ks-eight-extensions
    python3 -B eight_extensions.py /tmp/ks-eight-extensions

| Stage | A | B |
|---|---:|---:|
| Types | 6,705 | 6,705 |
| Search nodes | 100,616,470 | 139,112,628 |
| Colour checks | 99,841,541 | 138,431,685 |
| Successful colour checks | 84,049,958 | 117,969,365 |
| Last coordinate tests | 25 | 74 |
| Surviving cases | 0 | 0 |

One run used seven CPU seconds for this part. The four-base
input is separate.
