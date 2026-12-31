# Twelve common nonorthogonal rays if either direction is absent

**Theorem, computer-assisted.** For any finite uncolourable family
of distinct real rays in dimension three, take distinct directions
X,Y with X absent. There are **at least twelve other rays**
nonorthogonal to both X and Y. The count excludes Y even if
present. There is no order bound.

For perpendicular directions use the interiors of the orthogonal
frame by [047f](../interior/047f-fourteen-interiors.md).
For nonorthogonal directions use the notation and eleven-ray
bound of [057zn](057zn-outside-two-planes.md). Suppose the
number counted is eleven. Pass to a ray-critical uncolourable
subset and impose all perpendicularities and geometric bases.
All eleven remain, and Y remains by
[057zo](057zo-two-absent-normals.md). Every ray belongs to a
basis and has degree at least three.

## 1. The rays active at Y

Let h be the common perpendicular of X and Y. Call the rays
in X⊥ other than h the X-leaves and similarly for Y. Write F
for the eleven counted rays. Besides bases through Y there are

* t triples in F,
* a,b pairs in F completed by X-leaves and Y-leaves respectively,
* e pairs in F completed by h,
* s singletons in F completed by one leaf from each plane.

Put R = t+a+b+e+s. Each of the L X-leaves occurs among the
a+s bases. The rays active at Y, meaning nonorthogonal to Y
and distinct from it, are F and these L leaves. By
[030c](../active-extension/030c-eighteen-nonorthogonal.md)
and (1) of 057zn,

    7 ≤ L ≤ s+a ≤ 8−e.

Each ray of F has at most one neighbour in each plane. The a+e
pairs form a matching avoiding the s singletons, and likewise
for the b+e pairs. Consequently

    0 ≤ e ≤ 1,   3 ≤ s ≤ 8,   3 ≤ m = 11−s−a−e ≤ 4−e.

Adjoin X temporarily. By (2) of 057zn and its symmetric version
we have t+b ≥ 3 and t+a ≥ 3. Section 3 below uses the equality
case at X.

## 2. Marking the graph on F

As in [057zm §2](057zm-ten-common-nonorthogonal.md), generate
the complete perpendicularity graph on F up to isomorphism.
It is square-free, without isolated vertices by the degree
bound. This gives 20,112 graphs. Take every triangle as a
triple. For the counts above, choose the singleton set and mark
a,b,e edges outside triangles with X,Y,h respectively to
indicate their completions. Enforce both matching conditions,
the exclusion of singletons from marked edges, and coverage
of all eleven vertices by bases. Both ends of any h edge have
degree at least two within F, since h is their only neighbour
outside F.

Use unit representatives with C = X·Y > 0. Two geometric
tests help before assigning leaves.

* On an X or h edge uv the direction X lies in the span of
  u,v. For any other neighbour z of u in F,

      |X·z| = |X·v| |v·z| < |X·v|.

  Thus all such strict comparisons must be acyclic. Use Y
  similarly.
* Each ray v in F has nonzero weight w(v) = (X·v)(Y·v)/C.
  A singleton has weight one. In each marked pair and each
  triple the weights sum to one. Propagate known integer
  weights whenever only one is missing. Reject inconsistencies
  and forced zeros. No ray has three weight-one neighbours
  by the quadratic argument of 057zn.

In addition, **the weight-one rays in F induce a bipartite
graph**. Orient each such v so that p = X·v > 0. Then

    (Y−CX)·v = C(1−p²)/p > 0.

The projections of any two of these rays into the span of X,Y
have positive dot product in this orientation. Perpendicular
rays must therefore have nonzero h-components of opposite sign.
Isolates can take either colour.

## 3. Assigning X-leaves

Use each X edge as one unit and each singleton as another.
Partition these units into L nonempty groups, one per X-leaf,
introducing groups in order of first use. Two singletons
cannot use the same leaf, since their opposite leaves would
also have to coincide. Each other member of F outside the h
edge may have an additional contact to one group or none.
Degree one in F requires a contact on both sides. Different
units or additional contacts in one group cannot have adjacent
members, which would add a basis, or members with a common
neighbour in F, which would give a square.

For t+b = 3, 057zn (2) forces a basis (X,h,A) after adjoining X.
Here A is an original X-leaf lying in the span of X,Y. Its only
possible perpendicular within either plane is h. Thus its
group contains no singleton, and A cannot be paired with
another X-leaf. Every F neighbour v of A lies in the span
of X,h and has weight |X·v|² strictly between zero and one.
It cannot have received a known integer weight.

Moreover t+b = 3 gives equality in the first inequality of
[056y](../base-types/056y-the-cost-of-a-common-mate.md)
at v = X, z = Y. Indeed the bases untouched at X number
t+b+r(Y)−[Y,h are mates]. The equality condition at A
requires exactly two further contributions on distinct
neighbours outside (X,h,A). These neighbours must be in F.
An F neighbour contributes its number of occurrences among
the R bases, less one if it belongs to an X edge at A.
Require every contribution at most one and their sum two.
Keep all eligible groups for A.

## 4. A matching must obstruct all selections at Y = 1

Setting Y = 1 sets its neighbours to zero. This leaves R
contexts on F and the X-leaves. The b+e pairs remain as
required pairs and each singleton gives a required pair with
its X-leaf. The t+a triples remain intact.

Enumerate independent sets U in F meeting all t triples and
all b+e pairs. At each X-leaf the following rule is exact.

* If U misses its entire group the leaf must be selected,
  since it has at least one unit.
* Otherwise the leaf must be omitted and U must meet every
  unit in the group.

Discard choices failing the second rule. For each remaining
choice record a row consisting of the forced leaves. To
prevent a colouring, every row must contain a perpendicular
pair. Such pairs form a matching. Two paired groups cannot
have an F edge between them by the square condition.

Choose an unmet row with few available pairs and branch on
its first pair used. An empty list excludes that branch.
Stop as soon as every row is met, retaining only this partial
matching for the next tests. If t+b = 3 at least one eligible
A must still be unmatched.

## 5. Deletions and the interval test

A deletion here removes a vertex and all contexts containing
it. Extra edges omitted from the partial matching can only
make an independent selection harder.

* For L = 7 there are eighteen active rays. Deleting any one
  must restore a selection by
  [030d](../active-extension/030d-eighteen-active-reduction.md).
* For L = 8 there are nineteen active rays. No contradiction
  on fifteen or fewer is possible by
  [028](../active-rays/028-fifteen-active-rays.md) and
  [030b](../active-extension/030b-extending-the-fifteen.md).
  The fifteen-ray configuration requires twenty active rays
  in the full family. A contradiction on sixteen with at most
  eleven retained contexts is also impossible. Indeed all
  geometric active triples among the retained vertices are
  still listed. In particular two X-leaves would require X
  as their completion. Minimize required pair contexts and
  then extra edges as in
  [030](../active-extension/030-seventeen-nonorthogonal.md).
  Its only surviving graph on sixteen needs seven triples
  and five required pairs.

For L = 8 test all deletions involving at least one F ray
that leave sixteen vertices and at most eleven contexts.
For deletions entirely among leaves test all triples when
R ≤ 14, since each leaf deletion removes a distinct context. For
R > 14 the code instead tests every four-leaf deletion,
leaving fifteen vertices. In these leaf tests reuse the
choices U with the deleted leaf requirements ignored. For
the other tests recursively hit a remaining context with
few available vertices.

Finally use the [squared-cosine test](../squared_intervals.hpp)
at depth one. Keep all known edges on F and the X-leaves.
Adjoin X perpendicular to these leaves. For each Y edge and
each singleton adjoin a formal normal perpendicular to Y and
the two active endpoints of that context. These labels may
coincide. Include h perpendicular to X,Y if an h edge is
used or t+b = 3. Link h to both ends of any h edge and, in
the equality case, to A, trying each eligible unmatched
choice. A refutation on these necessary edges suffices.

## 6. Reproduction

Run [one_normal.py](one_normal.py) with assertions enabled and
a C++20 compiler. It uses [one_normal.cpp](one_normal.cpp)
and the graph generator from [two_planes.py](two_planes.py).

```sh
python3 -B one_normal.py
```

| Stage | Count |
|:---|---:|
| Graphs on F | 20112 |
| Covered markings after the initial singleton tests | 5273639 |
| Markings retained | 4544062 |
| X-leaf assignments | 53450289 |
| Assignments reaching matching search | 14751593 |
| Partial matchings after deletion tests | 351112 |
| Interval tests | 352596 |
| Unresolved | 0 |

All cases close, excluding eleven counted rays.
