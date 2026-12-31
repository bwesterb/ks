# Ten rays nonorthogonal to any two directions at any order

**Theorem, computer-assisted.** Let a finite uncolourable family
of distinct real rays in dimension three be given. For every
two distinct directions X,Y there are **at least ten other
rays nonorthogonal to both**, with no bound on the order.

For rays of the family this extends
[057zm](057zm-ten-common-nonorthogonal.md) to arbitrary order.
In particular, writing N for the order, d for geometric degree
and H for presence of the common perpendicular,

    d(X)+d(Y) ≤ N−12+H.

When either direction is absent, use the stronger twelve of
[057zp](057zp-one-absent-normal.md). For perpendicular X,Y
there are at least twelve interiors by
[047f](../interior/047f-fourteen-interiors.md), giving also
the displayed degree bound. Thus take X,Y nonorthogonal and
present. Call the counted set F and write f for its size.

## 1. Filling in projections without increasing f

Suppose f ≤ 9. Pass to a ray-critical uncolourable subset.
Both X,Y remain by 057zp. Relabel F and f for this subset.
Every vertex belongs to a basis and has degree at least three.
Write h for the common perpendicular of X and Y, and call
the rays in X⊥ except h the X-leaves and similarly for Y.

Adjoin h, the third members A,B of the bases (X,h,A) and
(Y,h,B), and the common perpendicular of each member of F
with each of X,Y. Impose all geometric perpendicularities and
bases. This finite enlargement preserves uncolourability and
leaves F unchanged. **Every vertex of F is now adjacent to h
or to exactly one leaf of each side.** These alternatives
are exclusive by uniqueness of the common perpendicular.

A Y-leaf is occupied if adjacent to a member of F. Let L be
the number of occupied Y-leaves and D the set of members of F
adjacent to h. We claim

    16−f ≤ L ≤ f−|D|.                                          (1)

The upper bound follows from the preceding observation.
For the lower bound select X, setting its neighbours to
zero. Bases through X are met. Removing the neighbours of X
from the other bases leaves active triples and required pairs
spanning X on the remaining rays, Y, F and the Y-leaves.

As in [057zm §1](057zm-ten-common-nonorthogonal.md), the
contradiction remains after dropping all unoccupied Y-leaves
and their incident contexts. Indeed such a leaf only needs
to be restored to satisfy a possible basis through Y. In this
active problem it has no other neighbour except possibly
the opposite leaf of that basis. Restore the leaves one basis
at a time, selecting one of the removed leaves if needed.

Every restriction retaining Y on at most sixteen active rays
admits an independent selection meeting the retained contexts
by the sixteen-ray argument of 057zm §1. That argument uses
only f ≤ 9, independently of N. Thus 1+f+L ≥ 17, proving (1).
The same bound holds on the other side. In particular

    f ∈ {8,9},      |D| ≤ 2f−16 ≤ 2.

This removes the dependence on the original leaf counts.

## 2. Bases away from the centres

Use the notation of [057zn](057zn-outside-two-planes.md) for
the enlarged family. The bases through neither centre are

* t triples in F,
* a,b pairs in F marked X,Y according to the type of leaf
  completing them,
* e pairs in F completed by h,
* s singletons in F, each completed by two opposite-side leaves.

Since a Y-marked pair uses two members of F at one leaf,
L ≤ f−|D|−b. Similarly for X. By (1) and 057zn (2),

    |D|+max(a,b) ≤ 2f−16,      t+min(a,b) ≥ 3.

Generate the complete perpendicularity graph on F up to
relabelling as in 057zm §2. It has no square. There is no
isolated vertex since each vertex had degree at least three
before enlargement and at most two neighbours outside F.
For the same reason vertices of D have degree at least two
in F.

Mark edges outside triangles with X,Y,h. The X,h marks
together form a matching and so do Y,h. An h mark occupies
all of D. Exchange the centres if necessary so the first
X or Y mark is X. Choose singleton vertices outside the
marked edges, covering every vertex outside triangles and
marks. The assignment X = Y = 1 cannot succeed, so no
independent set of F meets every triangle, every marked
edge and every singleton.

Apply the acyclic projection comparisons, integer weight
propagation and weight-one tests of
[057zp §2](057zp-one-absent-normal.md). When there is no
h mark, enumerate all possible D outside the singletons and
marks. In this case D is independent, since any internal edge
would have h as its completion.

## 3. One side suffices

Only the contradiction at X = 1 will be needed. Consider the
independent choices U on F meeting each triangle and each
X or h mark. This list cannot be empty since the contexts
alone would then contradict
[028](../active-rays/028-fifteen-active-rays.md) on f rays.

Partition F outside D into L nonempty groups in order of
first use. Each group consists of all the F neighbours of
one occupied Y-leaf. Keep the two vertices of every Y mark
together as a unit and take other vertices as individual
units. Two different units sharing a leaf cannot have an
edge between them, which would add a Y mark, or a common
neighbour in F, which would give a square. Two singleton
vertices cannot use the same leaf, since their other leaves
would also coincide.

Try B unoccupied or equal to one of these leaves. Its group
cannot contain a singleton, since the only perpendicular
of B in X⊥ is h. On the other occupied leaves enumerate
all partial matchings to indicate perpendicular pairs.
Groups of matched leaves have no edge between them by the
square condition.

At a leaf with group C and for a fixed choice U,

* the value one is allowed exactly when U misses C,
* zero is allowed exactly when U meets every Y mark and
  contains every singleton in C.

These rules cover every remaining context except those
through Y. With Y = 0 require B to be one if occupied,
opposite values on matched leaves, and some allowed value
on each unmatched leaf. With Y = 1 all leaves must allow
zero, already excluded in §2. Keep the matchings for which
no selection works.

Now try deleting any L−(15−f) occupied leaves and their
incident contexts. Every deletion must restore a selection
on the remaining sixteen active rays including Y, by §1.
Use the same choices U and allow either value of Y.
The remaining leaves of broken matches are now unmatched.
One bit per deletion tracks whether a selection works.

Finally use the [squared-cosine test](../squared_intervals.hpp)
at depth one on F, all occupied Y-leaves and their known
edges. Include X,Y,h with their prescribed edges, including
the h contacts D and B if occupied. For each X mark and
singleton add a formal X-leaf perpendicular to X and the
two remaining vertices of that basis. Different formal
leaves can represent the same ray.

## 4. Reproduction

Run [both_normals.py](both_normals.py) with assertions enabled
and a C++20 compiler. It uses [both_normals.cpp](both_normals.cpp)
and the graph generator from [two_planes.py](two_planes.py).

```sh
python3 -B both_normals.py
```

| Stage | f = 8 | f = 9 |
|:---|---:|---:|
| Graphs on F | 234 | 879 |
| Markings before choosing D | 479 | 93988 |
| Choices including D | 479 | 220928 |
| Partitions into occupied leaves | 479 | 1241357 |
| Matchings obstructing selection | 252 | 11512466 |
| Interval tests after deletions | 2 | 831539 |
| Unresolved | 0 | 0 |

All cases close using one side, proving the theorem.
