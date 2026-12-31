# Eight active rays in the closure

Let X be a family of at most 31 distinct real rays in dimension
three. Suppose it contains the thirteen Yu–Oh rays Y. Let C be
the twelve terminal completions and put \(P=X\cap(Y\cup C)\).
Assume \(|X\setminus P|\le14\). In particular this holds when
X contains one of the covered seventeen-ray graphs in
[073](../three-colours/073-seventeen-to-need-four.md).

Generate Q from P by repeatedly adjoining any ray of X
perpendicular to two rays already obtained. Put \(K=Q\setminus P\).
Let A consist of the **active** rays of K, meaning those
occurring in some basis of Q.

**Theorem, computer-assisted.** If X is uncolourable then
\(|A|\ge8\).

Thus at a seventeen-ray obstruction there are at least
**25 rational positions** in its coordinates. At least eight
rays outside the twenty-five positions \(Z=Y\cup C\)
already occur on bases within the rational part generated
from P. No coverage or criticality assumption on X is needed.

## 1. Old choices

Retain P and delete rays outside it while preserving
uncolourability until all remaining outsiders are essential.
Recompute Q, K, A on this smaller system. Each can only shrink.
Write \(k=|K|,a=|A|\). By [049zh](049zh-six-generated.md)
we have \(k\ge6\). By [049zg](049zg-two-new-bases.md) at
least two bases of Q meet K, so \(a\ge3\).

All members of K are rational by construction. In every
colouring of \(P\cup A\) one may set \(K\setminus A\)
to zero and thereby colour Q. Use this family of colourings.
For \(a\le7\) the following finite lemma suffices.

**Lemma.** Unless the nineteen-ray case of
[049q](049q-nineteen-fixed-vertices.md) occurs as in 049zg §2,
the family is nonempty and each member of Q is omittable by
some colouring in the family. Write \(c=|P\cap C|\).

* For \(a\le5\) and \(c\le4\), every pair can be omitted
  together.
* For \(a=6\) and \(A=K\), every pair can be omitted together
  when \(c\le5\). At \(c=6\) at most one pair is unavoidable.
* For \(a=7\) and \(A=K,c\le5\), at most one pair is unavoidable.

The nineteen-ray case already forces Conway–Kochen with ten
active rays. To apply the lemma otherwise let H be the graph
outside Q. It has order \(h\le\min(14-k,18-k-c)\le8\).
Every vertex has degree at least three in X and belongs to
a basis of X by essentiality. Each has at most one neighbour
in Q, and none of our colourings of Q extends. Hence
[049zi](049zi-unavoidable-pairs.md) applies.

* If \(a<k\), take a ray of \(K\setminus A\). By essentiality
  it occurs on a basis, necessarily with two vertices of H
  by closedness. It is always zero in our family. By 049zi
  this requires \(h=8\), giving \(k=6,c\le4,a\le5\).
  The lemma contradicts the required unavoidable pairs.
* If \(a=k=6\), by 049zi we have \(6\le h\le8\).
  For \(h=7,8\) we have \(c\le5\) and again there is no
  unavoidable pair. For \(h=6\) we have \(c\le6\), giving
  at most one unavoidable pair where eight are required.
* If \(a=k=7\), we have \(6\le h\le7\), hence \(c\le5\).
  The lemma gives at most one unavoidable pair where at
  least four are required.

**Additional consequence after minimising outside P.**
All of K is active. Indeed \(k\ge8\) gives \(h\le6\).
At \(h=6\) we must have \(k=8\) and hence \(A=K\).
At \(h\le5\) no basis contains two members of H and one
member of Q. To see this, H has minimum degree two.
A four-cycle is impossible. On at most five vertices the
only possibilities are a triangle, two triangles sharing
a vertex, a five-cycle or the empty graph. A five-cycle
would require a perfect matching of those mixed bases.
In all other cases every edge of H already lies in a
triangle of H. Thus a member of K outside A would occur
in no basis of X, contradicting essentiality.

It remains to prove the lemma.

## 2. Supports of active rays

Record the perpendicularity graph on A, the edges M sharing
a support in P, and the number of neighbours of each vertex
in P truncated to two. Use the same enumeration as in 049zh,
requiring every vertex of A to be on a triangle in A or on an
edge of M. Place rays greedily from those data, retaining
all possible support sets for each placed ray as in 049zh §1.

There is one change. The rays used in generating Q might
include rays of \(K\setminus A\) along the way. When generation
on A alone stops, **keep the case**. Every remaining vertex has
at most one neighbour in P and the only remaining types are
zero and one. For each type-one vertex x try its unique
support from Z, subject to the following conditions.

* Respect all decisions on which C positions must be present
  or absent. Each newly used member of C is required.
* With each previously processed vertex y adjacent to x,
  share a support exactly when \(xy\in M\). In the absence
  of such an edge of M, the support of x cannot be perpendicular
  to a support of y, since that gives a four-cycle.
* When x and a nonadjacent y share a neighbour in A, they
  cannot share a support in P.

If no rays were placed, the first support may be taken up
to signed coordinate permutations. It suffices to try an
axis, plane diagonal, body diagonal and terminal completion.

When every ray of a triangle remains unplaced but has a
prescribed support, use the rational part of the list in
[049zd §3](049zd-fourteen-rays.md). There are 112 unordered
triples of supports. Also test a triangle of three unplaced
rays in which only two have supports p,q but the third ray
has a placed neighbour r in A. The three labels are distinct
and pairwise nonperpendicular, since otherwise there would
be a second common perpendicular or a four-cycle. Require

\[
 D=\det(p,q,r)^2-4(p\cdot q)(q\cdot r)(r\cdot p)
\]

to be an integer square for primitive integer representatives.
Indeed the first unplaced ray lies in \(p^\perp\) and satisfies
the quadratic of 049zd §3. Writing \(s=p\times q\) and
using \(s,p\times s\) as coordinates in this plane, the
binary quadratic has discriminant \((s\cdot s)^2D\) by
expansion. A rational solution therefore requires D to be
a square. The checker uses a floating-point square root only
as a starting estimate and corrects it to the exact integer
square root.

Each recorded support set is the exact set of neighbours in
P for the realisation it represents. The other unplaced
directions need not be found. This may leave unrealised
assignments in the computation.

## 3. Testing the omission conditions

For each retained assignment use the 24 old choices on Z.
Try all independent subsets of A meeting every triangle of
A. Such a subset works with a given old choice precisely if
its vertices have no selected support, and on every missed
edge of M the shared support is selected. This is equivalent
to colouring \(P\cup A\) after restricting the old choice to P.

In the checker a bit on the 24 old choices records compatibility
with a given subset. Taking unions for subsets omitting one or
both requested vertices in A, and intersecting with the masks
omitting the requested old labels, tests every omission problem.

If R is the set of members of C already required, count a
pair of labels i,j against budget c only if
\[
           |R\cup(\{i,j\}\cap C)|\le c .
\]
This may overcount, since different optional positions need
not occur together. Never count labels excluded by a placed
ray. In particular any pair in the actual set \(P\cup A\)
that is unavoidable must be counted. A pair containing a
ray of \(K\setminus A\) is always omittable once single
omissions in \(P\cup A\) are established.

## 4. Verification

In this directory run

```sh
python3 -B yu_active.py
```

The [driver](yu_active.py) compiles the [checker](yu_active.cpp)
with assertions and signed-overflow checks enabled, and
generates all inputs. It uses the [same placement generator](yu_positions.hpp)
as 049zh. The following counts are before any deduplication
by the final set of positions. Cases with nineteen fixed
vertices as in §1 are skipped.

| a | All placed | Assignments | Failures of single omission | Maximum pairs at budgets 4, 5, 6 |
|---:|:---:|---:|---:|:---|
| 3 | yes | 44 | 0 | 0, 0, 0 |
| 4 | no | 2,614 | 0 | 0, 0, 0 |
| 4 | yes | 23,234 | 0 | 0, 0, 0 |
| 5 | no | 205,883 | 0 | 0, 0, 0 |
| 5 | yes | 377,856 | 0 | 0, 0, 0 |
| 6 | no | 6,726,530 | 0 | 3, 5, 8 |
| 6 | yes | 14,481,147 | 0 | 0, 0, 1 |
| 7 | no | 136,856,798 | 0 | 8, 12, 13 |
| 7 | yes | 180,018,333 | 0 | 1, 1, 7 |

If \(A=K\), every active ray is placed by the greedy procedure.
The table therefore proves the lemma.
