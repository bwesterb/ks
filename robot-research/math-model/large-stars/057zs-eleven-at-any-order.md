# Eleven rays nonorthogonal to any two directions at any order

**Theorem, computer-assisted.** For any finite uncolourable family
of distinct real rays in dimension three, take two distinct
directions X,Y. At least **eleven other rays** are nonorthogonal
to both. There is no upper bound on the order.

In particular for nonorthogonal rays X,Y of the family with
H indicating presence of their common perpendicular,

    d(X)+d(Y) ≤ N−13+H,

where N is the number of rays and d counts all perpendicular
neighbours. For N ≤ 30 this means two rays of degree at least
nine must have degree nine each, N = 30, and a common
perpendicular. A ray of degree eleven on thirty rays permits
no other degree above seven. For perpendicular rays in these
orders use the stronger bounds of
[047f](../interior/047f-fourteen-interiors.md), including
d(X)+d(Y) ≤ N−14 on a basis and N−15 outside one.

For the theorem it remains by
[057zq](057zq-ten-at-any-order.md),
[057zp](057zp-one-absent-normal.md) and 047f to exclude
exactly ten other rays nonorthogonal to two nonorthogonal
members X,Y. Write F for these ten rays. Use all geometric
bases and perpendicularities.

## 1. Enlarging the two planes

As in [057zu §1](057zu-removing-the-other-centre.md) adjoin
the common perpendicular h of X,Y, the other members A,B
of the bases (X,h,A) and (Y,h,B), and the common perpendicular
of each member of F with each centre. This leaves F unchanged.

Call the rays in X⊥ except h the X-leaves, and similarly for Y.
The bases avoiding both centres are

* t triples entirely in F,
* a,b pairs in F completed by X-leaves and Y-leaves respectively,
* e pairs in F completed by h,
* s singletons in F completed by one leaf from each plane.

The hand bound (1) of 057zu gives

    s+e+max(a,b) ≤ 7.                                         (1)

## 2. A smallest contradiction contains Y

A ray is active if distinct from X and
nonorthogonal to X. Use all active triples and pairs spanning
X as contexts. The active rays are F, Y and the Y-leaves.
A selection meeting every context and independent for active
perpendicularities would extend to a colouring with X selected
and its neighbours zero.

Keep a smallest contradictory subset of active vertices and
call them old. Each old vertex lies in a retained context.
There are at least eighteen old vertices by
[057zr](057zr-active-restrictions-at-ten.md).

If Y were absent, every old leaf would need a context arising
from one of the b pairs or s singletons. With two Y-leaves
a triple would require Y and a pair cannot span X. Thus by
(1) there would be at most seven old leaves and at most
seventeen old vertices. Consequently **Y is old**.

Keep every context on the old vertices, and every edge
incident to Y. Among the remaining perpendicularities outside
contexts retain an inclusion-minimal subset still giving a
contradiction. Removing any one of these extra edges now
permits an independent selection. Deleting any one old vertex
and all incident contexts still does so, since the constraints
only weakened.

Every old leaf has a retained neighbour among the old members
of F. Otherwise it can be restored at zero or chosen to meet
its sole context, a triple through Y or a pair with Y.
Every member of F has at most one Y-leaf neighbour. Thus
writing n for the number of old members of F and L for the
number of old leaves,

    18 ≤ 1+n+L,      17−n ≤ L ≤ n,       n ∈ {9,10}.

The active graph has minimum degree two, and every vertex
of an active triangle has degree at least three. As in 028,
a degree-one vertex or a degree-two vertex in a triangle
could simply be restored to complete its single context.

## 3. Generating the graph on the n old members of F

Generate the square-free graphs without isolated vertices up
to relabelling by the method of
[057zm §2](057zm-ten-common-nonorthogonal.md). Minimum degree
one here follows from the active minimum degree, since
a vertex has at most one neighbour outside these n vertices.
The graph can lack extra edges but retains every triangle.

On edges outside triangles mark

* X for an active pair spanning X, including a pair completed
  by h,
* Y for a pair in a triple completed by an old Y-leaf.

Let p,q be the numbers marked X,Y. Each type is a matching.
Choose a set S of singleton vertices whose active pair
partner is an old Y-leaf. They avoid both types of marks.
Every vertex must be in a triangle, marked edge or S.

Require the following conditions.

* p ≤ 3 by 057zr §5 on the full family. Also q ≤ n−L
  since each Y pair shares a leaf.
* For n = 10, t+p ≥ 3. Indeed t+a ≥ 3 by 057zn (2)
  with the centres exchanged. All ten members of F are
  retained here, so all a+e pairs are required active pairs.
* |S|+max(p,q) ≤ 7 by (1).
* No independent set meets all triangles, marked edges and
  singletons, since that would permit Y selected.
* Use the acyclic comparisons, integral weights and cone
  tests of [057zp §2](057zp-one-absent-normal.md).

Keep just the least marking in each orbit of the graph
automorphisms. The checker enumerates degree-preserving
permutations recursively, testing all adjacencies to the
already mapped vertices at each step.

## 4. Choices at Y and the minimality tests

Group the n vertices by their retained contacts to the L
leaves. Use each Y pair as a unit and each other vertex as
an individual unit. Introduce nonempty groups in order of
first use. Different units at a leaf cannot have an edge
between them, which would add a Y mark, or a common neighbour,
which would give a square. Two singleton vertices cannot use
the same leaf by uniqueness of the common perpendicular with
the opposite centre X.

Every Y pair and singleton must be assigned. Other vertices
may have no retained leaf edge if permitted by their degree.
In particular a vertex of degree one among the n vertices
must have a leaf edge and cannot occur in a Y pair, since
that would put it in a triangle at active degree two.
A vertex of degree two in a triangle among the n also needs
a leaf edge.

The occupied leaf B, if old, forms a pair context with Y.
It cannot serve a singleton. Among the other leaves, perpendicular
pairs form a matching and give the triangles with Y. No edge
between opposite groups is allowed by the square test. A leaf
outside all these contexts needs a Y mark or singleton in
its group.

Use the independent choices U among the n vertices meeting
every triangle there and every X mark. There must be a choice
since these contexts span X on fewer than fifteen vertices,
by [028](../active-rays/028-fifteen-active-rays.md). For
a leaf with group C,

* one is allowed exactly when U misses C,
* zero is allowed exactly when U meets every Y mark and
  contains every singleton in C.

With Y zero the leaf B if old must be one, and matched leaves
must take opposite values. Every other leaf needs some
allowed value. Branch over all choices of B and the matching
and require no solution with Y zero. Y one has already been
excluded in §3.

For minimality use the following checks, with one bit per U
for the first two.

* Deleting any leaf must permit a selection. Allow Y one
  when every remaining leaf can be zero. At Y zero omit the
  deleted leaf's condition and allow either admissible value
  at its mate if any.
* For any extra edge between a leaf and a member u of its
  group, deleting the edge must permit selecting both ends.
  Thus Y is zero, U meets the group only in u, and any
  opposite leaf must allow zero. All other groups obey
  their usual rules.
* Deleting Y or any of the n vertices must permit a selection.
  Check by branching on an unmet context with few available
  choices.
* Deleting an extra edge within the n must permit a selection
  using both ends. Select both, forbid their other neighbours
  and use the same test on the remaining contexts.

Finally add one formal horizontal normal per pair context,
perpendicular to both endpoints and to X. Apply the
[squared-cosine test](../squared_intervals.hpp) at depth one,
allowing coincidences of formal labels.

## 5. Colouring with Y selected

After both further tests, at depths eight and 34, fourteen
graphs remain, all ten members of F old. Two are on eighteen
active rays and twelve on nineteen. Use the same method as in
[057zt §2](057zt-active-restrictions-at-eleven.md). It works
with any number of old members of F when none is outside.

Set X zero, Y one and all Y-leaves zero. A context involving
a new Y-leaf and avoiding Y can only be

* a pair spanning X with one member of F,
* a triple with two members of F.

Test each possibility with a formal new leaf as in 057zr.
Try to choose an independent set on the old active rays
including Y, meeting every old active triple and the old
part of every new context that survives these tests.
Apply the four tests of 057zr §3 to certify that the
horizontal choices in X⊥ can be completed despite all
possible additional edges and pair contexts. All extension
tests use depth one. All fourteen graphs admit a single
choice covering all their surviving new contexts at once.

## 6. Reproduction

Run [ten_active.py](ten_active.py) with assertions and a
C++20 compiler supporting unsigned 128-bit masks.
[ten_active.cpp](ten_active.cpp) generates the two cases.
[ten_close.py](ten_close.py) rechecks the survivors at depths
eight and 34. Longer runs can be split by passing the sizes
9 and 10 separately to the first script, and then both output
files to the second. Progress is written to standard error.

```sh
python3 -B ten_active.py > /tmp/ten-active
python3 -B ten_close.py /tmp/ten-active
```

| Stage | n = 9 | n = 10 |
|:---|---:|---:|
| Graphs | 879 | 3839 |
| Markings | 260298 | 4466371 |
| Up to automorphisms | 165325 | 3211710 |
| Leaf assignments | 779078 | 295750172 |
| Contradictions before deletion tests | 12152504 | 3502027849 |
| Interval tests | 80909 | 7606371 |
| After depth one | 2 | 648 |
| After depth eight | 0 | 19 |
| After depth 34 | 0 | 14 |
| Without a certified colouring | 0 | 0 |

All cases close, excluding ten common nonorthogonal rays.
