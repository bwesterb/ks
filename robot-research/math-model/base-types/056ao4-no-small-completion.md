# The 26-ray obstruction cannot occur through order 31

**Theorem.** Every real set of at most 31 rays in dimension
three containing the 26-ray graph of
[056ao](056ao-three-full-triples.md) is colourable. Containment
requires just an injection preserving the specified orthogonal
pairs. The colouring respects all orthogonal pairs and all
geometric bases of the larger system.

Thus the two smallest placements from 056ao, although they
force X to be zero using the minimum possible number of bases,
cannot serve as part of a minimum Kochen–Specker set through
31. No rationality or generation hypothesis is imposed on the
other five rays.

## 1. Old supports

Write Q for the 26 old rays. By
[056ao2](056ao2-quintic-poles.md) there are just two choices,
labelled R and S by their quintics. Both have 49 edges,
9 bases and 631 colourings.

The **support** of an outside ray is the set of members of Q
perpendicular to it. Those with at least two supports are in
the finite set D of common normals of two distinct old rays,
excluding Q itself. Call a member of D an anchor if its
support contains an orthogonal pair.

Both placements give the following exact counts.

| Support size | No orthogonal pair | One orthogonal pair |
|---:|---:|---:|
| 2 | 140 | 21 |
| 3 | 6 | 1 |

These are all 168 elements of D. The induced graph on D has
10 edges for R and 2 for S. On each edge the two supports
are disjoint and at most one endpoint is an anchor.

For these checks the [driver](quintic_extensions.py) works
over \(\mathbb Q[v]\) modulo R or S. To obtain T in the
chart of 056ao2, multiply P by the leading coefficient of
the quadratic in T there and subtract a shifted multiple
of that quadratic to cancel the highest term of P. Repeat
until the remainder is \(dT-c\), with \(d\ne0\).
Use \(G=\operatorname{diag}(d,vd,c)\) as metric up to
scale. The common normal of rays a and b is represented by
\((Ga)\times(Gb)\). Start with \(X=(0,0,1)\),
\(E=(1,1,1)\), \(F=(1,-1,1)\) in this chart and reconstruct
the remaining rays by common normals. To compare projective
points, make the first nonzero coordinate rational by
multiplication by a field element. Remove the integer gcd
of all fifteen coefficients and fix the overall sign.

## 2. At most five outside rays

Suppose a counterexample exists and minimise its outside
set keeping Q. Every remaining outside ray is on a basis
and has degree at least three. Otherwise it can be restored
at zero if uncovered, or at the unique required value if
its only neighbours are its two mates in a basis.

Let H be the outside graph of order \(1\le n\le5\). It has
no 4-cycle, since two distinct rays have a unique common
normal. Mark the subset M of its edges in bases with an old
third member. These edges lie outside the triangles of H.
For each outside vertex record its support size truncated at
two. Enumerate these data up to simultaneous permutation of
the n labels. Apply the following necessary conditions.

* A vertex on neither a triangle of H nor an edge of M must
  be an anchor. Its basis would have to use two old rays.
* The true support size plus the degree in H is at least
  three. The support size is at least the degree in M,
  since each old support allows just one perpendicular mate.
* No two adjacent vertices of type two can lie on a common
  marked edge or both be anchors, by §1.

Assign each vertex of type two a distinct element of D,
requiring adjacency and nonadjacency in H to match the
known graph on D. For each vertex of type one try all 26
singleton supports. Type zero has empty support. No further
coordinates for types zero and one are needed.

On every edge the two supports intersect exactly when the
edge lies in M. An intersection then has just one element.
No member of one support can be perpendicular to a member
of the other, since this would give a 4-cycle. Vertices
with a common neighbour in H must have disjoint supports
for the same reason. These tests keep every possible real
extension.

## 3. Testing colourings

The [search](quintic_extensions.cpp) takes each independent
subset I of H meeting all triangles of H. Intersect the
631 old colourings with these requirements.

* For each vertex in I every member of its support is zero.
* For every anchor outside I at least one of the two old
  mates forming its old pair is one.
* For every edge of M missed by I the common old support is
  one.

Any surviving old colouring extends by I. These conditions
check all edges and every basis, including anchors that
already lie on a basis of another kind. As soon as only
vertices of type one off M remain to be assigned supports,
try I avoiding all such unassigned vertices. Success works
for every completion of those supports.

Run in this directory with Python 3 and a C++20 compiler.

~~~sh
python3 -B quintic_extensions.py
~~~

| n | Outside types | R search nodes | R colour checks | S search nodes | S colour checks |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 2 | 1 | 2 | 1 |
| 2 | 1 | 2 | 0 | 2 | 0 |
| 3 | 6 | 7,943 | 4,275 | 7,917 | 4,263 |
| 4 | 22 | 357,512 | 159,097 | 354,004 | 157,323 |
| 5 | 108 | 23,024,198 | 8,549,527 | 22,985,184 | 8,532,149 |

There are no failures for either placement. The row at two
has zero checks because every potential assignment already
fails a necessary test.

## 4. Stability under splitting

The exclusion persists in some open neighbourhood of each
placement even with labels splitting into two or more nearby
rays. More precisely, for each placement there is an
\(\epsilon>0\) such that any set of at most 31 rays containing
a ray within projective angle \(\epsilon\) of each old
position is colourable.

Otherwise take a sequence of counterexamples tending to the
placement at the 26 indicated positions. After labelling the
other rays arbitrarily and taking a subsequence, the order
and graph are constant and every label converges, by
compactness of the real projective plane. Merge any equal
limit rays. Orthogonal pairs remain orthogonal and distinct,
so every original basis persists. By the theorem the limit
is colourable, and its colouring pulls back to the fixed
graph. This is impossible.

In particular the nearby 27-ray family constructed by
separating \(H_B,H_D\) in
[056ao3 §5](056ao3-two-contact-patterns.md) is excluded for
sufficiently small parameter. This argument supplies no
numerical radius.
