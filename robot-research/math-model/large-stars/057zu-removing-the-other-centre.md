# Omitting one centre from the active problem at the other

**Theorem, computer-assisted.** Suppose a finite uncolourable family
of distinct real rays in dimension three has exactly eleven other
rays nonorthogonal to both X and Y. Consider the rays other than
Y nonorthogonal to Y. **Drop X and every context containing X.**
On all remaining active rays there is an independent selection
meeting every orthogonal triple and every orthogonal pair spanning
Y. The statement holds with X and Y exchanged.

Thus every contradiction at Y needs X itself. There is no order
bound, and the conclusion allows pairs spanning Y even if their
completions are missing.

## 1. Three blocks on each side, by hand

Use nonorthogonal X,Y in an uncolourable family, and allow any
number f of other rays nonorthogonal to both. Call their set F.
Adjoin the common perpendicular h of X,Y, the other members A,B
of the bases (X,h,A) and (Y,h,B), and the common perpendicular
of each member of F with each centre. This leaves F unchanged.

Call the rays in X⊥ except h the X-leaves, and similarly for Y.
As in [057zn](057zn-outside-two-planes.md), the bases avoiding
both centres are

* t triples entirely in F,
* a,b pairs in F completed by X-leaves and Y-leaves respectively,
* e pairs in F completed by h,
* s singletons in F completed by one leaf from each plane.

We claim the bound

    s+e+max(a,b) ≤ f−3.                                       (1)

Here both centres are present and a leaf need not occur in any
basis. Use unit representatives and the weights

    w(v) = (X·v)(Y·v)/(X·Y).

All singletons have weight one. Group the nonsingletons in
m = f−s−a−e blocks by keeping each of the a+e pairs together.
As in 057zn §2,

    3 ≤ t+b ≤ m + binom(m,2).

Indeed the lower bound is (2) there. A triple with two
singletons has weight −1 on its third ray. This ray serves
in at most one such triple by the quadratic of 057zn. In a
paired block at most one member can serve since their weights
sum to one. All other triples and the b pairs use a crossing
between blocks, at most one per pair of blocks.

If m = 2, equality requires a member of weight −1 in each
block. A paired partner then has weight two. Thus every weight
on F is integral. But t+b = 3 gives equality at X in the first
inequality of
[056y](../base-types/056y-the-cost-of-a-common-mate.md)
with second ray Y. Indeed the number of untouched bases at X
is r(Y)−1+t+b, where r(Y) counts bases through Y. Equality
requires two further contributions on distinct neighbours
of A outside (X,h,A). They must be in F since A has no
further perpendicular in either plane. Each such neighbour v
lies in the span of X,h, so

    w(v) = |X·v|² ∈ (0,1).

This is impossible. Hence m ≥ 3 and the symmetric bound gives
(1).

## 2. At most eight leaves in a minimum contradiction

Return to f = 11. Both centres are present and nonorthogonal by
[057zp](057zp-one-absent-normal.md) and
[047f](../interior/047f-fourteen-interiors.md).
Use the enlargement of §1. A previous contradiction on active
rays omitting X would survive it.

Take a smallest contradictory subset omitting X at state Y.
Call its vertices old. They consist of n old members of F
and L old X-leaves. There must be at least eighteen vertices
by [057zt](057zt-active-restrictions-at-eleven.md). Each old
vertex occurs in a context. The old contexts are

* triples on the n vertices,
* pairs there spanning Y, called Y marks,
* triples consisting of a pair there, called an X mark,
  and an old leaf,
* pairs spanning Y consisting of an old leaf and a singleton.

Two X-leaves would require X to complete a triple, and cannot
span Y. The last two kinds come from the a+s bases of §1.
For the last kind a completion by h would require X as the
other active endpoint. Every required completion in either
plane is present by the enlargement.

Write a′,b′,s′ for the numbers of X marks, Y marks and
singletons in these contexts. The Y marks include pairs
completed by h. Then

    18−n ≤ L ≤ a′+s′ ≤ 8,     b′+s′ ≤ 8.

The upper bounds follow from (1). Thus n is ten or eleven.
With n = 11 all t triples and all b+e Y marks are present,
so t+b′ ≥ 3. Each mark type is a matching avoiding the
singleton vertices. In particular 2a′+s′ ≤ n and s′ ≥ 3.

## 3. The finite check

Use [one_normal.cpp](one_normal.cpp) from 057zp with
`KS_OMIT_SECOND` equal to n. This checks the old active graph
by the same selection and matching method. The changes from
057zp are as follows.

* The graph on the n old members of F has no isolated vertex.
  Indeed the old active graph has minimum degree two, and
  each triangle vertex has degree at least three, since a
  degree-one vertex or a degree-two vertex in a triangle
  could be restored to complete its single context. At most
  one neighbour of each of the n vertices is an old leaf.
  Require degree at least two within the n vertices for
  endpoints of X marks, since those are in triangles.
* Use the counts in §2. There is no separate h mark and no
  test for A in the equality case. Try every singleton set
  and pair of mark matchings, using the order, weight and
  cone tests of 057zp §2. Assign all X marks and singletons
  to leaves, opening each of the L groups at least once.
  Each other old member of F may have a contact at one leaf
  or none, requiring one at degree one within the n vertices.
* Among the leaves perpendicular pairs are only exclusions,
  because X was dropped. Enumerate partial matchings hitting
  every otherwise valid independent choice as in 057zp §4.
  At each terminal matching require **every single vertex
  deletion** to restore a selection by minimality. Extra
  edges omitted from the partial matching only make this
  restoration easier.
* Use the interval test of 057zp §5 with formal normals
  for Y marks and singleton pairs. These labels can coincide.
  No separate h label is required.

## 4. Reproduction

Run [without_centre.py](without_centre.py) with assertions
and a C++20 compiler.

```sh
python3 -B without_centre.py
```

| Stage | n = 10 | n = 11 |
|:---|---:|---:|
| Graphs | 3839 | 20112 |
| Covered markings after initial singleton tests | 33718 | 5465474 |
| Retained markings | 22325 | 3524965 |
| Leaf assignments | 64111 | 59274638 |
| Assignments reaching matching search | 63406 | 50017927 |
| Interval tests after deletions | 31830 | 2973750 |
| Unresolved | 0 | 0 |

All cases close, excluding a contradiction omitting X.
