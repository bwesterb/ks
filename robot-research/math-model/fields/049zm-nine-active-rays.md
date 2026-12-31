# Nine positions beyond the Yu–Oh completion palette

Use the hypotheses and notation of
[049zj](049zj-eight-active-rays.md). In particular X contains
the thirteen Yu–Oh rays Y, has at most 31 distinct real
rays in dimension three, and at most fourteen lie outside
\(P=X\cap(Y\cup C)\), where C consists of the twelve
terminal completions. Let Q be the closure of P in X
under common perpendiculars and \(K=Q\setminus P\).

**Theorem, partly computer-assisted.** If X is uncolourable,
at least **nine** members of K lie on bases of Q.

In particular each covered seventeen-ray obstruction of
[073](../three-colours/073-seventeen-to-need-four.md) in such
a system already generates **at least 26 rational rays**.
There are at most five further positions. In a system
minimal outside P, every member of K is active and the graph
on those further positions is empty, one triangle, or two
triangles with a common vertex. No further position can
support a basis with a member of Q.

## 1. Six outsiders with one exceptional old vertex

First a graph lemma. Use a simple graph G without four-cycles.
Impose at most one selection on each edge and exactly one on
each triangle. Let Q be a set such that each vertex outside
Q has at most one neighbour in Q. Assume each outside vertex
has degree at least three in G and occurs on a triangle in G.
Write H for the outside graph, of order h at most six.

Let a nonempty family of colourings of Q be given. Permit
one exceptional vertex b of Q. Assume each other vertex of Q
can be omitted in some member of the family.

**Lemma.** If \(h=5,6\), suppose at most one pair in
\(Q\setminus\{b\}\) is unavoidable, meaning selected at
least once in every member of the family. For smaller h
no pair condition is needed. Then some member extends.

**Proof.** Use the support and matching M of
[049zf](049zf-eight-outsiders.md). H has minimum degree
at least two if nonempty. An edge of M has endpoints with
a common support, and no such edge belongs to a triangle
of H. M covers every vertex outside H triangles.

If H has no triangles, select independent representatives
of the at most three matched edges and drop those with
selected support. Such representatives exist by 049zf §2.
If H is a triangle, omit any one support other than b,
using a vertex without a support if available.
For two triangles meeting at z it suffices to be able to
select z. Failure requires its support to be b and always
selected. The four leaves have distinct supports, since
they have H degree two and share z as a neighbour. None
of their supports is b. A choice of one leaf from each
triangle works if both their supports are omitted. This
gives four unavoidable pairs outside b, impossible.

For clarity the cases with H triangles through six vertices
follow directly. Outside a triangle each vertex can touch
at most one member of it. Two triangles meeting at one
vertex cannot have an additional vertex of H with degree
two or more. Two contacts to leaves would close a four-cycle,
and contacts to the centre and a leaf would reuse a
triangle edge. Disjoint triangles allow at most one edge
between them. With only one triangle and further vertices,
the further vertices induce a graph without isolates.
If there are two, their contacts to the triangle would
form another triangle or a four-cycle. If there are three
they have to form a path. Its endpoints must contact distinct
triangle vertices and its middle vertex cannot touch the
triangle, again by the triangle and four-cycle tests.

**One triangle and a path.** Write the triangle as
\(a,d,e\) and the additional path as \(a,u,v,w,d\).
After reflection \(M=\{au,vw\}\). If the support of a is
unselected, choose a, adding v when the edge \(vw\) needs
a selection. Otherwise u and a are forbidden. In that case
one may take either of d,e with unselected support and
again add v if needed. The three triangle vertices cannot
all have their supports forced to one, since any supports
there are distinct.

**Two disjoint triangles.** Call a joining edge, if
present, the bridge. First suppose the bridge is not in M,
including the case of no bridge. In each triangle choose
two vertices whose supports are different from b, allowing
an absent support. At least three of the four cross pairs
are nonedges. If the two corresponding supports can be
omitted, select those two vertices. Failure therefore
requires each such pair to have two distinct present supports
forming an unavoidable pair. All four supports on the chosen
vertices are distinct. Within either triangle this follows
from the common neighbour test, and a repetition across
the triangles on a bridge would put it in M. Hence there
are at least three unavoidable pairs outside b.

Finally let the bridge lie in M, with support p.
The other four vertices are leaves with supports different
from p. Whenever a pair of leaves on opposite sides have
both supports omitted, extension is possible. If p is
selected, choose the leaves. Otherwise choose one of the
leaves and the opposite bridge endpoint. This proves the
lemma when \(p=b\), since all four leaf supports would
then have to be distinct and give four unavoidable pairs.
For \(p\ne b\), take a leaf on each side with support
different from b. Their supports are distinct, or else
omit the common support as just shown. Each must form an
unavoidable pair with p, by the option of choosing that leaf
and the opposite bridge endpoint. This gives two distinct
pairs outside b, finishing the proof.

## 2. Deleting a degree-two ray of the closure

Minimise X outside P as in 049zj. Put \(c=|P\cap C|\) and
let H be the graph outside Q. By 049zj all of K is active
and \(|K|\ge8\). Assume equality and exclude the nineteen-ray
case of [049q](049q-nineteen-fixed-vertices.md), since in
its forced completion there are ten active rays. Now
\(h\le\min(6,10-c)\). If \(h\ge5\), then \(c\le5\).

Suppose b in K has degree two within Q. Since it is active
it lies in exactly one basis there. Any colouring of
\(Q\setminus\{b\}\) extends to Q by reading its two
neighbours. In particular every omission on the smaller
set is preserved. Also **the remaining seven positions are
still generated from P**. Both neighbours of b had to
be generated before b, so no later step could use it.

We claim that on this smaller set each single vertex is
omittable, and if \(c\le5\) there is at most one unavoidable
pair. Call the seven remaining positions D. Their number a
of active vertices is at least five, since deletion of b
destroyed just one basis. As in 049zj, colour the active
positions and set the inactive ones to zero.

* The assertion on single omissions follows from the
  finite lemma in 049zj §1.
* If \(a=5\), the table in 049zj §4 already gives no
  unavoidable pair through budget five. If \(a=7\), all
  seven are generated, so the lemma gives at most one.
* If \(a=6\) and all six are generated using only P and
  those six, again the table gives no unavoidable pair.
* If only some of the six are generated in this manner,
  the first additional test in §3 gives no unavoidable
  pair through budget five.
* If none of the six are generated in this manner, each
  has at most one support in P. The sole inactive member
  of D is needed in the construction. Use the second
  additional test in §3, which permits the inactive member
  to be selected as well.

This proves the claim. Extend the indicated colourings
across b and apply the graph lemma with exceptional vertex b.
All its degree and triangle hypotheses follow from essentiality
outside P. This contradiction proves that every member of K has
degree at least three within Q.

The third test in §3 now applies. It gives each single
omission on Q and at most one unavoidable pair through budget five.
The graph lemma applies again, using any b, a contradiction.
This excludes \(|K|=8\).

Since \(|K|\ge9\), at most five outsiders remain in the
minimised X. The stated graph description follows from §1.
For the original X the count of active vertices can only
increase, since all generating steps and bases are preserved.

## 3. Additional tests

Use the [driver](yu_active.py), [checker](yu_active.cpp) and
[generator](yu_positions.hpp) of 049zj, with the following
specialisations. The third column counts assignments after
the nineteen-ray exclusion.

| Test | Positions and conditions | Assignments | Failures of single omission | Maximum pairs at budgets 4, 5 |
|---:|:---|---:|---:|:---|
| 6 | Six active, strictly between zero and six placed | 5,125,944 | 0 | 0, 0 |
| 7 | As below | 7,253,330 | 0 | 0, 0 |
| 8 | Eight active and placed, each of degree at least three within Q | 662,463 | 0 | 0, 1 |

For test 7 use all seven generated positions, six active.
Require each active vertex to have at most one support in
P. At most five terminal completions are permitted. Try
every independent selection on the seven positions and
test old choices exactly as in 049zj. For test 8 enforce
\(\deg_K(v)+t(v)\ge3\), where \(t(v)\) is the truncated
support count from 049zh. Truncation is safe because every
vertex has degree at least one in K.

Run all three in this directory.

```sh
python3 -B yu_active.py --core
```
