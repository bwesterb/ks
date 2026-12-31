# Seven bases survive every frame deletion through order thirty

**Theorem, computer-assisted.** On at most 30 distinct real rays in
dimension three require at most one 1 in every perpendicular pair
and exactly one in each of T listed orthogonal triples. If this
system is uncolourable, **at least seven listed bases avoid any
given orthogonal frame**.

The frame can be unlisted or partly absent. In particular deleting
the three rays of a redundant basis leaves at least seven listed
bases, just as for an indispensable one. No criticality hypothesis
is needed. Without the order bound the sharp minimum is six by
[056](056-six-after-deleting-a-basis.md). We do not claim that seven
is attainable through order thirty.

## 1. Tests on triples and extra pairs

Write r(x) for the number of listed bases through x, zero for an
absent ray. For every orthogonal triple B = {a,b,c},

    r(a) + r(b) + r(c) ≤ T − 7 + 2 [B listed].

Indeed two distinct orthogonal triples share at most one ray.
Summing the listed version gives Σₓ r(x)² ≤ T(T−5). For a
perpendicular pair a,b the bound becomes

    r(a) + r(b) ≤ T − 6,

and equality requires a listed basis whose third ray belongs to no
other listed basis. In a search for additional right angles, forbid
a pair outside all listed bases as soon as its sum exceeds T−7.

* At T = 12, two rays of multiplicity three can be perpendicular
  only in a listed basis with private third ray.
* At T = 13, two rays of multiplicity four cannot be perpendicular.
  A four and a three require a listed basis with private third ray.
  No basis has three rays of multiplicity at least three.
* At T = 14, two fours or a five and a three require a listed
  basis with private third ray.

## 2. Interior and plane budgets

Take B as coordinate frame. Suppose exactly six listed bases
avoid it, the only case to exclude after 056. Following that note
call a ray interior if all coordinates are nonzero. A non-axis
ray with coordinate i zero is in the plane Hᵢ. Write g for the
number of interior triples among the six, sᵢ for the number of
side bases consisting of two interiors and a non-axis ray in Hᵢ.
We have g + Σsᵢ = 6.

Drop every interior outside the six and every non-axis plane ray
outside the entire list. Each can be restored at zero. There remain
m ≥ 14 interiors by [047c](../interior/047c-thirteen-interiors.md),
applied **before** adjoining any missing axes. Thus g ≥ 2 since
the six use at most 12+g interior occurrences. The sign test of
056 §3 rules out g = 2. At g = 3 each sᵢ is one. At g ≥ 4 their
sum is at most two.

By [027c](../zero-arcs/027c-nine-required.md), T−r(i) ≥ 9 at every
axis. Hence at most one axis is absent. If i is absent then each
other axis belongs to at least three listed bases. Now adjoin that
axis if needed and list **all** geometric bases containing any axis.
Make no other change. In particular do not complete the plane rays
in perpendicular pairs. Let kᵢ count existing pairs of non-axis
plane rays in Hᵢ and put k = Σkᵢ. The strengthened list has 7+k
bases. Applying 027c again gives

    kⱼ + kₗ ≥ 3      for each j ≠ l,       k ≥ 5,       kᵢ ≤ k−3.      (1)

If all axes were present then m+3+2k ≤ 30, so m ≤ 17. At m = 17
every plane ray has a mate. For one absent axis i, the other
two planes already have at least three pairs each, giving m ≤ 16.

## 3. Necessary projection classes

Fix axis i as the pole. Exactly uᵢ = 6−sᵢ listed bases are untouched,
meaning they avoid the pole and all neighbours of the pole. Use
[051l §§1–3](../connectivity/051l-quadrant-switches.md) with
these bases. Its argument works for an arbitrary positive list.
The four sector choices meet every geometric basis through the
pole or a neighbour. Count misses only on listed untouched bases.
The independent perturbation of projection groups still works
because all perpendicular pairs are imposed.

Group the interiors by their neighbours in Hᵢ. Two present
perpendicular plane rays give a single group of neighbours. Each
unpaired plane ray gives another group. Every interior without a
present normal has a singleton group. Weight each interior by its
number of occurrences in the uᵢ bases. Orient interiors to have
positive coordinate i. In any one group the four octants correspond
to the four directed quadrants, since the projections have both
coordinates nonzero and agree modulo 90°. No other plane ray can
project into such a group. If w₀,…,w₃ are its four quadrant weights,
in cyclic order, the sweep of 051l gives

    Σ wⱼ ≤ uᵢ,        ½ Σ |wⱼ₊₁ − wⱼ| ≤ uᵢ − 4.

We need just the following consequences, also valid on **subsets**
of a group with each occurrence count capped at two.

* A subset having weight greater than uᵢ−4 requires a paired group.
  Indeed an unpaired group has weight only on opposite quadrants.
* At uᵢ = 5 every quadrant weight is at most two and at most one
  may be two. At uᵢ = 4 each is at most one. These follow from
  max wⱼ − min wⱼ ≤ uᵢ−4 and the bound on the sum.

At uᵢ = 4 there are exactly four interior triples and both side
bases have label i. Any one of those triples has three distinct
groups, all paired, hence kᵢ ≥ 3.

This also settles the budget for an originally absent axis i.
Only the sᵢ side bases could have retained non-axis rays in Hᵢ.
If sᵢ = 2 then kᵢ ≥ 3 would require six such rays, impossible.
Thus Hᵢ has at most one non-axis ray, and kᵢ = 0. Put

    K = floor((27−m)/2).

In every case k ≤ K except possibly when one axis was absent,
m is even and **its plane has no non-axis ray**. In that case
k ≤ K+1. Indeed any one ray in the exceptional plane would use
the one unit of space saved by the absent axis.

## 4. Branching only on actual contacts

Start with the preassigned octants and blocking rows of 056 §§3–4.
For i = 1,2,3 let hᵢ(x) be the normal of interior x within Hᵢ,
whether present or absent. Use the same signed log ratios as 056,

    σᵢ(x) = sign(xⱼ xₗ),     vᵢ(x) = σᵢ(x) log |xⱼ/xₗ|

in cyclic coordinates i,j,l. For distinct interiors x,y interpret
the relation of type i as

    Rᵢ(x,y)  iff  vᵢ(x) = vᵢ(y) and hᵢ(x), hᵢ(y) are both present.

Together with the diagonal this is exactly the group equivalence
in §3. Equal σᵢ means the same normal, opposite σᵢ means perpendicular
normals. Each side edge of label i imposes Rᵢ on its endpoints.
A type zero relation is an actual perpendicular pair of interiors.

To see why the rows still apply, choose an axis a and a subset S
of interiors independent in the initial graph, hitting every
interior triple and each side edge with label a. All of Hₐ takes
zero. In every other plane demand zero at each **present** normal
of a selected interior. Demand one at each normal of a side edge
missed by S. These demands extend exactly unless some perpendicular
pair occurs in S, or two demands conflict on the same normal or
on a pair of perpendicular normals. For an unpaired plane ray give
it the demanded bit or zero if none. On every paired plane class
exactly one must be selected by the added requirement through its
axis. The possible conflicts give precisely the old blocking rows
with the interpretation above. Missing normals create no conflict.

Each Rᵢ implies signed log equality, so the order tests of
[047d](../interior/047d-orders-of-signed-log-ratios.md) apply.
We never infer Rᵢ from numerical equality alone. As in 056, extra
geometric triples may be unlisted. Keep the two relaxations there
for perpendicularities creating such a triple.

## 5. Counting compulsory pairs in a search node

In a fixed plane the currently imposed Rᵢ relations partition the
interiors into classes that can still merge. Each must fit the
quadrant bounds of §3. Mark a class compulsory if it contains both
signs σᵢ, exceeds the weight bound uᵢ−4, or at m = 17 contains an
endpoint of a side edge of label i. Such a class must belong to a
paired group in a real solution. This includes singleton classes
when required by the weight test.

Join two compulsory classes if their union violates the quadrant
bounds or any cross relation is already excluded by a branch
decision or geometric test. A clique gives a lower bound Lᵢ on
kᵢ. Test cliques through size four. Include the lower bound three
at uᵢ = 4, and one in every plane when k ≤ 5 by (1).

Use the upper bound M = K on k, allowing K+1 for even m only if
some plane still has all singleton classes. A nontrivial class
already certifies a present normal in that plane. Require ΣLᵢ ≤ M.
By (1) at most M−max(3,Lⱼ+Lₗ) pairs remain in plane i. With at most
one, all compulsory classes there must merge. With at most two,
any two neighbours of one class must merge. The code applies one
such consequence at a time and repeats the test after each merge.
All these tests are necessary conditions. No sufficiency of the
class graph is assumed.

## 6. Reproduction

Run in this directory with Python 3 and a C++20 compiler using
libstdc++.

    python3 -B seven.py

[seven.py](seven.py) reuses the incidence generator of
[six.py](six.py), reads the signed order code of 047d, and inserts
the [plane budget](budget.hpp) into a temporary copy. It widens
the bit masks to 64 bits for signed variables and 136 bits for
pairs of interiors. The final counts should end in zero leaves.

At g = 3 the sign argument of
[056d §2](056d-essential-basis-at-six.md) gives the initial words
012,013,023. At g ≥ 4 a side label is absent, so every octant must
be omitted by some triple. Use 012,013,023,123. The table gives the
remaining words up to permutations of the octants. For two side
edges the cases are equal words, disjoint words and one common
letter. Each identification of occurrences within octants gives
an incidence form as in 056 §4. In addition two side edges of the
same label cannot share an interior, since its unique normal in
that plane would determine the entire basis.

| g | Remaining words | m = 14 | m = 15 | m = 16 | m = 17 |
|---:|:---|---:|---:|---:|---:|
| 3 | 23,13,12 | 5 | 1 | 0 | 0 |
| 4 | 01,01 | 43 | 6 | 1 | 0 |
| 4 | 01,23 | 36 | 4 | 1 | 0 |
| 4 | 01,02 | 132 | 14 | 1 | 0 |
| 5 | 012,01 | 576 | 109 | 12 | 1 |
| 5 | 012,03 | 549 | 109 | 13 | 1 |
| 6 | 012,012 | 388 | 125 | 27 | 4 |
| 6 | 012,013 | 773 | 243 | 50 | 6 |

All 3,230 forms start the relation search. It visits 52,830,652
nodes. No assignments of blocking relations survive, so no numerical
coordinates or floating-point approximations are needed.

| m | Starts | Search nodes | Leaves |
|---:|---:|---:|---:|
| 14 | 2,502 | 453,993 | 0 |
| 15 | 611 | 12,949,524 | 0 |
| 16 | 105 | 13,444,332 | 0 |
| 17 | 12 | 25,982,803 | 0 |

## 7. Incidence counts before geometry

These are the structure lists discussed in
[notes 8](../../for-math-model/008-most-structures-are-not-flat.md).
Start from all archived structures, impose r ≤ T−9 by 027c, the
six-survivor bound of 056, then the uniqueness and private-ray
tests of 056d, finally the seven-survivor bound above. Here assume
ray-criticality for the private-ray test.

| n | T | All | 027c | 056 | 056d | Seven | Affected | Pairs removed |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 12 | 348 | 229 | 227 | 227 | 213 | 26 | 34 |
| 30 | 12 | 127 | 91 | 90 | 90 | 87 | 9 | 12 |
| 29 | 13 | 9,388 | 8,051 | 7,923 | 7,804 | 7,348 | 577 | 733 |
| 30 | 13 | 3,083 | 2,678 | 2,645 | 2,613 | 2,500 | 178 | 222 |
| 29 | 14 | 280,530 | 270,815 | 267,608 | 265,404 | 255,614 | 4,549 | 4,964 |
| 30 | 14 | 99,515 | 95,417 | 94,323 | 93,564 | 90,492 | 2,657 | 3,103 |

The last two columns concern the structures still present in the
Seven column. For a search listing **all** geometric bases, consider
extra pairs that create neither a triangle nor a four-cycle. These
are exactly pairs at distance greater than three in the graph of
edges from the bases. Among them count pairs whose r sum equals T−6,
now forbidden by §1. Affected counts structures losing at least one.
No other structure or pair filters are included.

The optional [inventory.py](inventory.py) reads the same external
archive as [032](../flat-cost/032-flat-search-cost.md). Set
`KS_RESULTS` to the archive root and run `python3 -B inventory.py`.
This archive plays no part in the proof.
