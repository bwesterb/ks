# Unavoidable pairs at a closed set

Let G be a finite simple graph without a four-cycle. A colouring
means at most one selection on each edge and exactly one on each
triangle. Let Q be a set of vertices such that every vertex
outside Q has at most one neighbour in Q. Take a nonempty family
of colourings of Q.

* Suppose every vertex of Q can be omitted in some member of
  the family, and **none** of the colourings extends to G.
* Call a pair of distinct vertices in Q unavoidable if every
  member of the family selects at least one of the two.
* Assume the outside vertices have degree at least three in G
  and each lies on a triangle in G. One may always reach this
  situation by peeling, as in [049zf](049zf-eight-outsiders.md).
  The following results refer to the outside graph H remaining
  after peeling. Put \(h=|H|\).

**Theorem, computer-assisted.** For \(h\le8\) the following
table gives necessary lower bounds.

| h | Unavoidable pairs | Disjoint unavoidable pairs |
|---:|---:|---:|
| 0–5 | impossible | |
| 6 | 8 | 2 |
| 7 | 4 | 2 |
| 8 | 1 | 1 |

If \(h=8\) and there is just one unavoidable pair, then H
has triangles \(zab,zcd,efu\) and precisely the two other
edges \(ae,cf\). Both other edges lie on triangles with a
vertex of Q.

There is a stronger test when a vertex in Q that supports
an outside edge is always unselected. In that case \(h=8\),
there is exactly one such outside edge, and Q has **at least
five unavoidable pairs including two disjoint ones**.

For perpendicularity graphs of distinct real rays in three
dimensions there is also a field conclusion. Given coordinates
over a field F for Q, all of H has coordinates in a tower of
at most two quadratic extensions of F. For \(h=7\) one
quadratic step suffices. Through \(h=7\) every outside vertex
has a neighbour in Q. At \(h=8\) at most one lacks a neighbour
in Q.

## 1. Role tests

Let M consist of the edges of H with a common neighbour of
their endpoints in Q. They form a matching, avoid the edges
of triangles in H, and cover all vertices of H not on those
triangles. Each edge of M constitutes a role, as does each
vertex of H outside the matching. Its support is its neighbour
in Q if present, common to the endpoints in a matched role.

An old colouring determines a bit on each role, one if the
support is selected and zero otherwise. To compute all
nonextending bit strings, temporarily let the role bits
vary independently. For a fixed string, try each independent
set U meeting all H triangles. Require

* bit one on every edge of M missed by U,
* bit zero on the role of every member of U on an H triangle.

These conditions exactly characterise the existence of an
extension. Necessity follows by taking the outside selections.
For sufficiency drop from U all vertices whose role bit is
one. Each H triangle keeps a selection and each edge in M
keeps one precisely if its bit is zero.

Mark any subset of roles whose bits are known to be zero.
In particular we may mark all roles with absent or always
unselected support. Restrict the nonextending strings to
those zero on the marks. Every role must still have a zero
somewhere in this list, by the hypothesis on the old family.

Whenever a pair of roles has no simultaneous zero in the
remaining list, their supports exist, are distinct and form
an unavoidable pair in Q. Indeed absent or identical supports
would allow the two zeros by omitting at most one vertex.
To count distinct required pairs, enumerate all partitions
of roles into classes of equal support. Absent supports may
use private dummy classes. Exclude identifications of roles
joined by an edge in H or with a common neighbour in H.
In the first case they would be a single matched role, and
in the second case the support would close a four-cycle.
Exclude identifications within a required pair as well.

Record the number of distinct required pairs after passing
to classes. It is safe to use the original list of strings
without further restricting it to strings constant on the
classes. This can only reduce the count of required pairs.

## 2. Results and reproduction

In this directory run

```sh
python3 -B closed_pairs.py
```

The [checker](closed_pairs.py) uses the graph generator of
[047](../interior/047-twelve-interior-rays.md) for all H
without four-cycles and of minimum degree at least two.
There are respectively 1, 1, 7, 16, 79 graph and matching
cases at orders 3, 5, 6, 7, 8, counting labelled matchings
on representatives. The table counts graph, matching,
marks and partition, with the minimum number of required
pairs in the last column. Only the displayed rows occur.

| h | Marks | Matched marks | Cases | Minimum |
|---:|---:|---:|---:|---:|
| 6 | 0 | 0 | 3 | 8 |
| 7 | 0 | 0 | 13 | 4 |
| 7 | 1 | 0 | 1 | 8 |
| 8 | 0 | 0 | 217 | 1 |
| 8 | 1 | 0 | 235 | 6 |
| 8 | 1 | 1 | 13 | 5 |
| 8 | 2 | 0 | 87 | 8 |

Except in the unmarked eight-vertex row, the required pairs
include two disjoint ones. In that row a count of one requires
three H triangles with exactly one intersecting pair and two
matched edges. This forces the shape stated in the theorem,
by the last case of 049zf §5.

## 3. Field bound

Now mark just the absent supports. No matched role is marked.
A marked vertex must have degree at least three in H.
Under these conditions the only surviving rows have zero
marks, or one mark at order eight.

Initially only Q is placed. Whenever a vertex has two placed
neighbours, adjoin it by a cross product. Whenever this
stops, try each triangle of unplaced vertices having at least
one placed neighbour at each vertex. Choose one such neighbour
as label for each vertex. These three labels \(p,q,r\)
must be distinct and pairwise nonperpendicular. Otherwise a
second common perpendicular or a four-cycle would result.
The first vertex x of the triangle satisfies

\[
      x\perp p,\qquad
      (x\cdot q)(x\cdot r)-(x\cdot x)(q\cdot r)=0 .
\]

Indeed the other two vertices form an orthogonal basis of
\(x^\perp\), one perpendicular to q and the other to r.
The binary quadratic on \(p^\perp\) is nonzero at
\(p\times q\), so a projective solution uses at most a
quadratic extension. The other vertices follow by cross
products.

For the surviving cases the checker minimises the number
of such triangle steps. The counts at one and two steps
respectively are as follows.

| h | Absent supports | One step | Two steps |
|---:|---:|---:|---:|
| 6 | 0 | 2 | 1 |
| 7 | 0 | 13 | 0 |
| 8 | 0 | 144 | 73 |
| 8 | 1 | 38 | 21 |

This gives the field assertion. It concerns the remaining
vertices after peeling. The field of deleted positions need
not obey the same bound.
