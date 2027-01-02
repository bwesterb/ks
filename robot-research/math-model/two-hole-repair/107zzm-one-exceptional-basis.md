# At most one exceptional basis from seventeen onwards

Let X be ray-critical and uncolourable on at most thirty
distinct real rays in dimension three. Impose every perpendicular
pair and all T geometric bases. An exceptional basis has three
private axes each of degree three.

**Theorem, partly computer-assisted.** At T ≥ 17 there is
**at most one exceptional basis**. In particular any ray x
with at most fourteen bases off it occurs in an independent
selection meeting every basis except one and **generating X**.
Double the exceptional basis if present and off x, then use
[107zze §1](107zze-many-misses.md) and
[107zzk](107zzk-generation-at-any-base-count.md).

## 1. Two groups force nine disjunctions

Suppose F and G are exceptional. Remove all six axes, leaving
Y with n ≤ 24 rays covered by k = T−2 bases. Each removed
axis has one external neighbour. The groups A and B of
these neighbours belong to Y and are disjoint triples by
[107zze §2](107zze-many-misses.md#2-exceptional-misses-and-their-contacts).
A row of Y is an independent choice meeting all its bases.
Every row contains A or B in full, since otherwise we can
restore one axis in each of F,G and colour X.

Consequently, for **every** a in A and b in B, Y forbids
giving a and b zero simultaneously. Conversely all nine
forbidden pairs suffice for the row condition. By
[093](../forced-one/093-two-wings-at-twenty-four.md),
the intersection of the rows is empty. In particular each
group occurs in some row missing the other.

The condition on pairs is used here as follows. No three
rows can have all three pairwise intersections of size below
three. And if any row contains A, then B must lie in the
intersection of all rows missing A. This intersection only
needs to be checked for triples A contained in the chosen row.

## 2. Thinning the extra pairs

Keep all pairs lying in bases and all six external contacts.
Discard extra pairs in Y to obtain an inclusion-minimal
set preserving the row condition. This weakened system is still
uncolourable and every ray deletion still allows a colouring.

* Every retained extra pair has a witness among the rows formed
  with just the basis constraints of Y. That row must contain
  both endpoints, neither whole group and no other retained
  extra pair. This follows by deleting the pair and restricting
  a colouring. Thus the same witness test works while building
  any subset of the retained pairs, even before the groups are
  assigned if we drop the condition on them.
* Every ray of degree two in the weakened Y belongs to A or B.
  Otherwise it has degree two also in the weakened X. Restore
  it after deletion according to its two mates' values.
* If a basis D in Y shares no ray with any other, all its axes
  have degree at least three in the weakened Y. Suppose one
  has degree two and belongs to A. Delete D and F from X. On
  the at most 24 remaining rays prescribe zero at a different
  member of A, which lies outside D since A lies in a row.
  This is possible by 093. Restore the corresponding axis of
  F and the original axis of D. The two are compatible and
  this gives a colouring, a contradiction.

## 3. Generating the basis diagrams

By [104d](../projective-incidences/104d-seventy-five-on-thirty.md)
we have 3k ≤ M(24) ≤ 55, whence k ≤ 18. Use
[104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md)
and [104g](../projective-incidences/104g-perpendicular-pairs-through-twenty-three.md)
for M on smaller orders. Keep the multiplicity restrictions
and determinant signs in
[107zzl §3](107zzl-two-exceptional-bases.md#3-generating-bare-diagrams).

The bases can always be ordered so that the first j, for
12 ≤ j ≤ 15, cover at most j+9 rays. Start with any fifteen.
If j bases cover exactly j+9 rays, then 3j < 2(j+9), so some
ray occurs just once. Remove its basis. If the bound was
strict, remove any basis.

Generate the first twelve on 18–21 rays by 107zzl with the
multiplicity bounds for T = 20. Add one basis at a time
following the order above. Each new pair joins vertices at
distance at least four before the addition. Allow new vertices,
remove duplicate graphs and impose signs before every
extension. Test each completed stage with the actual
multiplicity bounds for T = k+2.

| k | Graphs | Passing signs |
|---:|---:|---:|
| 12 | 9,615 | 6,873 |
| 13 | 34,152 | 17,620 |
| 14 | 131,657 | 41,235 |
| 15 | 484,085 | 83,894 |
| 16 | 137,148 | 952 |
| 17 | 384 | 6 |
| 18 | 0 | 0 |

## 4. Search and checks

For each bare graph form all rows and store the mask of rows
hit by each candidate extra pair. Such a pair has endpoint
multiplicity sum at most T−9 by
[092f](../eight-off/092f-extra-pairs-through-thirty.md).
Require distance at least four and determinant signs when it
is added alone. At most M(n)−3k pairs may be added.

At each step retain the rows still independent. Require
nonempty rows with empty total intersection and the witness
test of §2 on the extra pairs already added. Disallow further
pairs creating triangles or squares. If three remaining rows
have pairwise intersections all of size below three, branch
only on pairs hitting one of these rows, by §1. Otherwise
test for a cover and continue with every available pair
hitting a remaining row. Exclude earlier sibling pairs at
each step.

To test for a cover use the intersection in §1 and check
the conditions of §2. Whenever any assignment of A,B passes,
apply the determinant signs to Y with the added pairs.
Every surviving graph is excluded already on Y by
[the squared-cosine intervals](../squared_intervals.hpp)
at depth ten. The checker includes the test after restoration
as well. It is never reached.

| T | Graphs | Bare rows | Nodes | Graphs with cover | Pass signs | Pass intervals |
|---:|---:|---:|---:|---:|---:|---:|
| 17 | 83,894 | 1,985,526 | 6,939,575 | 465,995 | 27,904 | 0 |
| 18 | 952 | 8,801 | 5,620 | 374 | 273 | 0 |
| 19 | 6 | 21 | 6 | 1 | 1 | 0 |
| 20 | 0 | 0 | 0 | 0 | 0 | 0 |

Run [the driver](two_groups.py) with Python 3 and a C++20
compiler supporting unsigned 128-bit integers. It reuses
the first-stage generator from [107zzl](exceptional_bases.cpp)
in [the checker](two_groups.cpp). Keep assertions enabled.

    nice -n18 python3 -B two_groups.py
