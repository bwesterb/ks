# Fourteen rays outside a closed set of Yu–Oh positions

Let Y be the thirteen Yu–Oh rays, represented by all nonzero
vectors of \(\{-1,0,1\}^3\) up to sign. Let C be the twelve
rays represented by signed permutations of \((1,1,2)\).
Write \(Z=Y\cup C\). Work with distinct real rays in dimension
three and impose all geometric bases and perpendicularities.

**Theorem, computer-assisted.** Suppose X contains Y,
\(|X|\le31\), and \(P=X\cap Z\). If at most fourteen members
of X are outside P and each of them has at most one neighbour
in P, then X has a colouring.

In particular, given Y and at least four members of C, an
uncolourable system through 31 rays must contain a new common
perpendicular of two members of P. The result applies to each
of the six covered 17-ray obstructions to a proper three-colouring
in [073](../three-colours/073-seventeen-to-need-four.md). It
also applies with fewer members of C at smaller orders.

Here a neighbour means a perpendicular ray. A common perpendicular
of two members of Y is always in Z. Moreover each member of C
is perpendicular to just two members of Y, and these two are
perpendicular to each other. No two members of C are perpendicular.
These facts can also be checked by integer dot and cross products.
Thus any required new common perpendicular has a member of C
as at least one of its two neighbours. Its direction is rational
in the coordinates defining Y.

## 1. Mixed bases and roles

There are 24 colourings of Z. On Y take one axis, one ray
from each of the two remaining plane-diagonal pairs, and then
optionally the unique body diagonal perpendicular to none of
the three selections. Every member of C is forced by its two
neighbours in Y. Use the restrictions to P of these 24 old
choices. In fact the proof needs only that these choices are
valid, that each member of Z is selected in some choice and that
any two can be avoided together. The driver checks these facts.

Suppose there is a counterexample. Retain all of P. Delete
outsiders while preserving uncolourability, stopping when every
remaining outsider is essential. An essential vertex lies in
a basis and has degree at least three. In fact one can always
place a vertex on no basis at zero. A vertex of degree two on
a basis is determined by its two neighbours, and can likewise be
added to any colouring.

Let H denote the graph induced on the remaining outsiders.
Its order h lies between 3 and 14. It has no four-cycle, since
two rays have a unique common perpendicular. By hypothesis each
vertex of H has at most one neighbour in P, called its support.
Consequently H has minimum degree at least two.

The bases meeting H consist of the triangles of H together
with triples having two vertices of H and one support. Each edge
on the latter list joins two endpoints with the same support.
The edges on this list form a matching M in H. None lies in an
H triangle and the matching covers all vertices on no H triangle.

Give each edge of M a role, and give each remaining vertex a
role by itself. A role is assigned its support as a label, or
the null label if it has no support. Only singleton roles of
H degree at least three may have a null label. The following
tests apply to pairs of different roles.

* If two of their vertices have a common neighbour in H,
  their labels cannot be the same member of P.
* If two of their vertices are adjacent, their labels cannot
  be the same member of P either, since otherwise the edge
  would belong to M. Nor can their labels be perpendicular,
  since that would give a four-cycle.

Use Z as the full palette for non-null labels. Only the C
labels actually used need to be counted. Reject if their
number plus h exceeds 18.

## 2. Conditions from all choices on H

Take an independent set T of H meeting every H triangle.
Write A for the roles of the edges of M missed by T. Write B
for the roles containing a member of T in an H triangle.
These two lists are disjoint.

Suppose an old choice S selects every label in A and avoids
every label in B. Null labels count as unselected. Combine
the old choice on P with T, dropping any selected outsider
whose support was selected. No dropped vertex was on an H
triangle. On each matched edge, the result has exactly one
selection among its two ends and its support. All other
perpendicular pairs are respected as well.

For a counterexample, every T thus gives a necessary condition
on the labelling. If \(L(v)\) is the set of old choices selecting
the label of role v, we must have

\[
      \bigcap_{v\in A} L(v)
          \subseteq \bigcup_{v\in B} L(v).
\]

Take the empty intersection to be all 24 choices. The two
facts about choices in §1 immediately rule out \(A=\varnothing\)
with \(|B|\le2\), or \(B=\varnothing\) with \(|A|\le1\).
Remove duplicate rows and any row containing another on both
sides. Failure of the inclusion for a larger row would also
be failure for the smaller row.

## 3. Supported triangles

Choose a subset U of the actual unsupported vertices in H
meeting every triangle that has any unsupported vertex. Make
U inclusion-minimal with that property. Equivalently each
vertex of U lies in some triangle meeting U only there, and
every triangle avoiding U is fully supported. Enumerate all
subsets of eligible singleton roles satisfying the first test.
Give U the null label. Require the vertices of each triangle
avoiding U to be supported. Other eligible roles may still
receive either kind of label.

Let a fully supported triangle have respective labels p,q,r
in Z. These three labels are distinct and pairwise
nonperpendicular. Its first ray x is perpendicular to p.
The second and third rays are along \(x\times q\) and
\(x\times(x\times q)\). Hence

\[
      (x\cdot q)(x\cdot r)-(x\cdot x)(q\cdot r)=0 .
\]

This quadratic on \(p^\perp\) is nonzero at \(p\times q\).
Use the same [exact roots routine](yu_completion.py) as
[049s](049s-dominating-yu-oh.md), now trying all triples from Z.
Require that no outsider lies in Z and that among
\(Y\cup\{p,q,r\}\) each has exactly its specified support.
This gives 900 labelled placements on 506 unordered triples
of labels. Distinct ways of labelling the same three positions
are retained.

Two such triangles sharing a vertex or joined by an H edge
must be defined over the same field. Indeed the positions on
one triangle are obtained from any one position by repeated
cross products with rational supports. Across a joining edge,
the other endpoint is likewise determined by its neighbour
and its support. The propagation works in both directions.
Comparing rational or squarefree quadratic field labels
therefore suffices.

Enumerate these pairs of placements. Require the support test
above using both triples of labels together. Record whether
the triangles share a vertex, are joined by an edge of M, or
are joined by an edge outside M. For disjoint triangles at
most one joining edge is possible by the four-cycle condition.
For each triangle put the label at the point of attachment first,
followed by the unordered other two. Keeping both orders of the
two triangles gives 2,778 rows.

## 4. Search

Generate H with the [generator](../interior/generate.cpp) of
[047](../interior/047-twelve-interior-rays.md). At each H
enumerate all eligible matchings, all the sets U from §3 and
the constraints from §2. Use 24-bit masks for the old choices.

For each row keep the old choices still compatible with the
already assigned roles, with membership required on A and
nonmembership on B. Discard a row when no choice remains.
Reject if a choice remains after the last role of that row
is assigned. When one role is left, restrict its possible
labels by this condition. When two are left, keep labels
participating in at least one pair satisfying the condition
and the distance tests in §1. With one missing label of a
fully supported triangle apply the 506-entry list. At a fully
labelled such triangle use also the 2,778-entry list to
narrow possible labels of its neighbours.

Always try one label per orbit under signed permutations of
coordinates fixing previously assigned labels. These permutations
preserve Y and C and permute the 24 old choices. At each complete
assignment test the graph consisting of Y, the used C positions
and H, including every specified perpendicularity. Use
[squared-cosine intervals](../squared_intervals.hpp) at depth
one. Omitted old positions or contacts can only weaken this
last test.

## 5. Reproduction

From this directory use the [driver](yu_closed.py) and
[checker](yu_closed.cpp) with assertions enabled.

```sh
work=$(mktemp -d)
for n in 11 12 13 14
do
  g++ -std=c++20 -O3 -march=native -DKS_INTERIORS=$n \
      ../interior/generate.cpp -o "$work/gen"
  "$work/gen" > "$work/g$n"
done
g++ -std=c++20 -O3 -march=native -fsanitize=signed-integer-overflow \
    -fno-sanitize-recover=all -I.. yu_closed.cpp -o "$work/closed"
python3 -B yu_closed.py > "$work/labels"
cat "$work/labels" "$work"/g1[1234] | "$work/closed"
```

The graph files contain 25,180, 126,864, 964,358 and 8,783,462
graphs respectively, before testing for minimum degree two.
The first file includes sizes 2 through 11. The others have
one order each.


Across the 9,899,864 input graphs, 185,713,955 choices of
graph, matching and U remain after the elementary row tests.
The search visits 1,757,546,526 assignment nodes and sends
44,998,886 complete assignments to the interval test.
All are refuted.
