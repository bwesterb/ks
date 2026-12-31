# Eight outsiders require at most two omissions

**Theorem.** Let G be a finite simple graph containing no
four-cycle, even with chords. Impose at most one selection on
each edge and exactly one on each triangle. Let Q be a set
of vertices with the following property.

* Every vertex outside Q has at most one neighbour in Q.

If at most eight vertices lie outside Q, there exists a set
\(S\subseteq Q\) of size at most two such that **every**
colouring of Q avoiding S extends to G. Through five outside
vertices one omission suffices and through two none is needed.

In particular, if every set of at most two vertices of Q can
be omitted by some colouring of Q, at least nine outside
vertices are needed for uncolourability. This applies to
perpendicularities of distinct real rays in dimension three,
where two rays have a unique common perpendicular. Here Q is
any set closed under taking the common perpendicular of two
members when that perpendicular is in the system.

The proof for eight is by hand. The jump from eight to nine **does**
matter for the stated universal extension of colourings. Take
three disjoint outside triangles, each of their nine vertices
having its own private neighbour in the independent set Q,
with no other edges. For any two omissions one of the three
triangles can have all its neighbours in Q selected. This is
also geometrically realisable by choosing three generic frames
and then generic private neighbours in their perpendicular
planes. The same examples with one or two outside triangles
show the jumps at three and six outside vertices.

## 1. Reduction and strategy

Temporarily delete any outside vertex on no triangle or of
degree at most two in the current graph. This is safe for the
extension of any colouring. On restoring the vertices in
reverse order, use zero for a vertex on no triangle. At a
degree-two vertex on a triangle its two neighbours determine
the value uniquely.

Denote the remaining outside graph by H. It has minimum
degree at least two unless it is empty. Call a neighbour
in Q a support. The triangles meeting H are the triangles
of H and the triples formed by one support and an edge of H.
The latter edges form a matching M in H and belong to no H
triangle. Every vertex of H outside its triangles lies on
an edge of M. Say that a set meets a triangle or edge if it
contains at least one of its vertices.

Our usual strategy is to find an independent set T of H
meeting every triangle and every edge of M. If T uses at most
two vertices lying on H triangles, take S to consist of their
supports, where present. Given any colouring avoiding S,
drop from T all vertices with a selected support. No vertex
on an H triangle is dropped. An edge of M keeps its selection
exactly when its common support is unselected, as required.
This proves extension. We will need a different strategy
in exactly one case.

Write t for the number of H triangles. Two triangles meet
in at most one vertex. Their incidence graph on vertices and
triangles has no cycle using at most four triangles. Indeed
two in a cycle would share an edge. With three, their three
distinct junctions would make another triangle sharing an
edge with one of them. Four distinct junctions give a
four-cycle. Thus any four triangles form a forest of incidences
and would use at least nine vertices. Consequently \(t\le3\).

We use several consequences of the four-cycle condition.
A vertex outside a triangle can be adjacent to at most one
of its vertices. Two disjoint triangles have at most one edge
between them. An edge of M and a disjoint triangle also have
at most one edge between them. The last fact uses that the
ends of a matched edge have no common neighbour in H. For
the same reason there is at most one edge between two edges
of M.

## 2. At most one triangle

If \(t=0\), M consists of at most four disjoint edges covering
H. At each edge mark the endpoint with fewer contacts to other
edges, breaking ties arbitrarily. Each mark has at most one such
contact. Start with all marks selected. The conflicts are disjoint.

* For two conflicts, one must switch one endpoint in each
  conflicting pair of marks. All marks already have their
  one contact. Some choice of the two opposite endpoints
  is nonadjacent, since otherwise the four opposite endpoints
  form a four-cycle.
* For one conflict between marks 1 and 2, try switching 1
  or 2 alone. If both fail, the opposite endpoints at 1
  and 2 must be blocked by **different** other marks, say
  3 and 4 respectively. Switch 1 and 3 together. These two
  opposite endpoints cannot be adjacent since the contact
  between their matched edges was already used. Neither
  remaining mark has a contact left to block them.

If \(t=1\), let A be its triangle. Call a matched edge
joining A to an outside vertex a bridge. The outside ends of
the bridges are pairwise nonadjacent, since an edge between
two would close a four-cycle through A.

With no bridge there are at most two matched edges outside A.
Choose independent endpoints on them. At least one vertex of
A remains available. With bridges and at most one additional
matched edge, first select an endpoint of that additional
edge hitting at most one outside end of a bridge. Such an
endpoint exists since there are at most three bridges. If it
hits one, choose the A end of that bridge. The two selections
cannot be adjacent since a matched edge has no common neighbour
in H. Otherwise choose any available vertex of A. Complete
the selection with the outside ends of the remaining bridges.
When there is no additional edge simply start with any vertex
of A.

The only other possibility has one bridge \(ax\), with
\(a\in A\), and two further matched edges. Try choosing a.
Failure requires that a hits one endpoint of each further
edge, say u and v, and that the opposite endpoints are adjacent.
Now x can hit none of the four endpoints. A contact with u
or v would form a triangle on \(ax\), and a contact with an
opposite endpoint would give a four-cycle. Also u and v are
nonadjacent since otherwise there is a second triangle. Choose
x, u, v and either of the other vertices of A.

## 3. Two disjoint triangles

Call them A and B. There are at most two further vertices,
each on an edge of M. If these form a matched edge to one
another, select either end. If M has an edge between A and B,
at least one of its ends remains available. Choose that end,
then a vertex of the opposite triangle missing both selections.
If M has no such edge, each triangle has at least two available
vertices and there is at most one edge between the triangles.
This argument also works with no further vertices.

The remaining cases have one or two further vertices on
bridges to A or B.

**No matched edge between A and B.** Select the outside
ends of all bridges if independent. Each triangle has at
least one available vertex. A problem can arise only if the
sole available vertices are adjacent to each other. Then both
outside ends hit different vertices of each triangle. Drop
one outside end in favour of its bridge partner. This partner
is available and cannot hit the previously available vertex
of the other triangle.

If instead the two outside ends x and y are adjacent, their
bridges go to different triangles by the four-cycle condition.
Choose y and the bridge partner of x. The latter cannot hit
y since the bridge belongs to no H triangle. In the triangle
containing the partner of y, at least one vertex is available.

**A matched edge \(ab\) between A and B.** Suppose one
bridge is \(cx\) with \(c\in A\). Select b. Any bridge
endpoint outside the triangles misses b, since it is already
adjacent to another vertex of B or would form a four-cycle
through \(ab\). With only one bridge choose c as well. If a
second bridge goes to A, choose c and the outside end y of
that second bridge. If it goes to B, choose its outside end
y and then c if possible. In case y hits c, x and y must be
nonadjacent since \(cx\) belongs to no H triangle. Choose
x, y and the vertex of A other than a and c, keeping b.

## 4. Two triangles with a common vertex

Write them as \(zab,zcd\). No two leaves from opposite
triangles can be adjacent, since they share z and this would
make another triangle. At most three further vertices occur.
Each of them can hit at most one leaf among all four, since
all four have neighbour z. If it hits z it misses every leaf.

Suppose two further vertices form a matched edge. Select z,
as well as the outside end of a bridge to a leaf if there
is one. A bridge to z is already met. If the matched edge
cannot now be met, z must hit one end x and the outside
end u of a leaf bridge must hit the other. Replace the
selection of z by x and one leaf on each triangle, avoiding
the partner of u. This works since x misses every leaf and
cannot hit u by the matched edge condition. In this failure
case there was no bridge to z.

Otherwise all further vertices are on bridges. Select z
and the outside ends of the leaf bridges. A conflict requires
two of these ends, one on each wing. On one of the wings
there is just one such bridge. Choose its leaf, and choose
one leaf of the opposite wing. Take the outside ends of all
bridges not yet met. Any remaining outside ends of leaf
bridges belong to the same wing and cannot conflict. In case
there is a bridge to z, the two conflicting leaf bridges
were the only leaf bridges. Choose their two leaves, leaving
only the outside end of the bridge to z to add.

## 5. Three triangles

There are seven or eight vertices, and three possibilities
for the intersections.

**Common centre z.** Choose z. If there is a further vertex,
its bridge goes to z or to a leaf. In the latter case select
the further vertex as well, since it cannot hit z.

**A path of three triangles.** Call the junctions z and w,
and the two outer triangles A and B, containing z and w
respectively. The only possible matched edge within the
seven vertices joins outer leaves \(a\in A,b\in B\). Indeed
all other possible pairs are already adjacent on a triangle
or have a common neighbour. With no such matched edge choose
the eighth vertex if present, then whichever junction is
available and an available leaf of the opposite triangle.
An eighth vertex has a bridge and can hit at most one junction
and at most one leaf on the opposite triangle.

If \(ab\in M\), use either \(z,b\) or \(w,a\).
When an eighth vertex has its bridge to a junction, choose
the option containing that junction. Otherwise add the eighth
vertex to one of the options. A bridge to the other leaf
in A permits \(z,b\), since a contact with z would make
a triangle on the bridge and one with b would give a
four-cycle through a. Use the symmetric choice for B.
A bridge to the third vertex of the middle triangle permits
both options, by the same triangle and four-cycle tests.

**Two triangles through z and a disjoint third triangle.**
This uses all eight vertices. A matched edge between the
two parts can only join z or a leaf to the third triangle.
If there is at most one such edge, select z and a vertex of
the third triangle. Use the endpoint in that triangle if the
matched edge comes from a leaf, otherwise take any vertex not
hit by z.

The two-edge case has exactly the following form, up to names.

    H triangles       zab, zcd, efu
    M edges           ae, cf

There can be no other edge between the two parts since
each of the two triangles through z already has its contact
with the third triangle. This is the exceptional case.
Require only that the supports of **z and u** are omitted
when present. If both matched supports are unselected, take
\(a,c,u\). If exactly one is unselected, take z and that
edge's endpoint in the third triangle. If both are selected,
take \(z,u\).

All cases use at most two omissions. With five or fewer
vertices the only two-triangle case has a common vertex and
no further vertices. Selecting the common vertex suffices
with one omission. With fewer than three vertices H is empty.


## 6. Nine vertices and three omissions

Here is a separate small **computer-assisted** extension.
Through nine outside vertices there is a set S of at most
three vertices of Q such that every colouring of Q avoiding S
extends. The example in the introduction shows sharpness.

More strongly, suppose a family of colourings of Q can omit
any two or fewer vertices together and **none** of those
colourings extends. If there are nine outside vertices, all
the following conclusions hold.

* Each outside vertex has a support in Q, and this support
  is selected in some member of the family. At least six
  distinct supports occur.
* H has three or four triangles. Each matched edge has
  an endpoint on one of them.
* When H has three triangles, the supports on different
  roles are distinct. A role is one edge of M, or one
  vertex not on M.

The reduction in §1 must retain all nine vertices, since
otherwise two omissions suffice. Use the same graph H and
matching M. A selection of supports gives a bit on each role,
with the bit zero if a support is absent. Temporarily allow all
these bits to vary independently.

For a fixed bit string, try each independent set T meeting
every triangle of H. Require a one on the role of each edge
of M missed by T and a zero on the role of each member of T
on an H triangle. These tests are necessary and sufficient
for some T to work. A successful T can be trimmed as in §1.
For necessity use the actual set selected on H.

Call a set of roles safe if every bit string zero on those
roles passes. A safe set of size at most three always exists.
Taking the supports on its roles gives the first assertion.
A safe set of size at most two contradicts the assumption
that none of the given colourings extends. In the remaining
cases **each role lies on a safe triple**. Thus a role whose
support is absent or never selected would allow an extension
by omitting the supports on the other two roles. Also any
two roles in one safe triple must have distinct supports.

Use the [checker](nine_outsiders.py) in this directory.

```sh
python3 -B nine_outsiders.py
```

Generate H by [047](../interior/047-twelve-interior-rays.md).
Across the graphs on nine vertices of minimum degree two
there are 337 graph and matching pairs, counting labelled
matchings on each representative. The minimum size of a safe
set is one, two or three on respectively 106, 199 and 32
pairs. The last 32 have the following counts.

| Triangles in H | No matched edge | One | Two | Three |
|---:|---:|---:|---:|---:|
| 3 | 6 | 11 | 9 | 4 |
| 4 | 1 | 1 | 0 | 0 |

The checker verifies the matched-edge condition. To check for
repeated supports, exclude pairs of roles on a common safe
triple, pairs having a common neighbour in H and pairs joined
by an H edge. Indeed a shared support on an edge would put the
two vertices in the same role. The only case with any pairs
left is the entry with four triangles and one matched edge.
There are at most two possible repetitions among its eight
roles. This proves all assertions.

**Field consequence.** For real rays, if Q is given by
coordinates over a field F, each component of H has coordinates
over at most a quadratic extension of F. Every component has
a triangle by the matched-edge condition. Its three labels
are distinct pairwise nonperpendicular rays in Q, since a
repeat or a perpendicular pair would give a four-cycle. For
labels \(p,q,r\) solve for the first vertex x on \(p^\perp\)
by

\[
      (x\cdot q)(x\cdot r)-(x\cdot x)(q\cdot r)=0 .
\]

This quadratic is nonzero at \(p\times q\). Each next vertex
is obtained by crossing one already placed neighbour with its
support in Q. Thus each component needs only its first root.
