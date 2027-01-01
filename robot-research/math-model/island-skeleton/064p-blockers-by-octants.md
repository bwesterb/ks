# Counting blockers at a missed basis by octants

Take finitely many distinct real rays in dimension three,
all perpendicularities and a list of orthogonal triples.
Suppose an independent selection S meets every listed
basis except F. Use F as the three coordinate axes.
A **blocker at i** is a member of S perpendicular to eᵢ.
Each member of S is either one such blocker or an
**interior**, with all coordinates nonzero. A blocker
at i has a sign, the sign of the product of its two
nonzero coordinates.

**Hand theorem.** In an uncolourable system, if S has no
interiors, every axis has blockers of both signs. In
particular |S| ≥ 6.

If the interiors of S all lie in one projective octant,
then at each axis some blocker has the sign of that
octant on the corresponding pair of coordinates.

Consequently any **five** independent rays meeting
all but one basis in an uncolourable system have one
of the following forms, listing the numbers of blockers
at the three axes up to permutation.

| Blockers | Interiors of S | Further necessary conditions |
|:---|---:|:---|
| 2,1,1 | 1 | With the interior positive, both single blockers and at least one of the double group are positive. The interior meets at least two bases. |
| 1,1,1 | 2 | The interiors together meet at least three bases. If in the same projective octant, all three blocker signs match that octant. |

This rules out **2,2,1** as well as **3,1,1**. The all-side
case is already implicit in [Rule B](../../notebook/23-sharper-rules.md).
Indeed a basis containing a blocker and disjoint from F
has just that blocker as side ray. The octant argument
below is the early exit of
[047 §3](../interior/047-twelve-interior-rays.md).
It keeps track of the particular selection S, including
the possibility of selected interiors.

## 1. One axis and one octant

A projective octant is a choice of signs for the
coordinates up to simultaneous reversal. For octant q
write σᵢ(q) for the sign of the product of coordinates
other than i. The three signs have product one and
specify q uniquely. Fix i and q. Select every available
ray in the **closed** octant q with nonzero ith
coordinate. This includes eᵢ. Two selected rays can be
oriented with all coordinate products nonnegative and
the ith one strictly positive, so this is independent.

A basis through a blocker at j ≠ i is always met.
To see this take i = 3 and change signs so q is the
positive octant. A blocker at 1 has form (0,1,a). If
a > 0 it is selected. If a < 0 the other slots, when
both have nonzero third coordinate, are

    (s,−a,1),       (t,−a,1),        st = −1−a².

One is selected. If instead one is horizontal the other
is (0,−a,1), also selected. The same applies at 2.

A basis through a blocker at i of sign opposite to
σᵢ(q) is also met. In the same coordinates this blocker
has form (1,−c,0) with c > 0. Either the basis contains
e₃, or the other two slots can be written

    (cs,s,1),       (ct,t,1),        st = −1/(1+c²).

Again one is selected.

Thus if q contains every interior of S and no blocker
at i matches σᵢ(q), the selection meets all bases and
gives a colouring. This proves both claims on signs,
using all four octants if there are no interiors.
Moreover each axis needs at least one blocker since
otherwise we could simply add the axis to S. This
leaves the two rows in the table for |S| = 5.

## 2. Bases through the interiors

Let J be the set of axes with exactly one blocker and
put m = |J|. For i in J, the selection of §1 at i meets
every basis through a blocker for either of the two
octants in

    Qᵢ = {q : σᵢ(q) is opposite to the blocker sign at i}.

So each of these two selections must miss some basis
through an interior of S.

A basis through an interior cannot contain an axis. If
it has a zero coordinate on any slot, just one slot has
a zero coordinate. Indeed two such slots in the same
coordinate plane would force an axis. Two in different
planes have nonzero inner product. Say the basis has
label i if its zero occurs at coordinate i. By the
calculation of §1, a basis with label i is always met
by selections at any j ≠ i. The calculation does not
require the slot with a zero to belong to S.

Every remaining basis through an interior has all three
slots interior. These occupy three different projective
octants, since two in the same octant cannot be
perpendicular. Thus this basis misses just one octant,
regardless of which axis we use.

Suppose h of the m labels in J occur on bases through
interiors of S. This costs at least h bases. For each
of the m−h remaining labels i, both octants in Qᵢ
must be missed by entirely interior bases. The sets Qᵢ
for two different axes intersect in a singleton.
Consequently the number of bases through interiors of S
is at least h plus

* zero if m−h = 0,
* two if m−h = 1,
* three if m−h ≥ 2.

This proves the remaining table entries. In the first
row, if the sole interior lies in just two bases, each
must have a label, one at each single blocker, with
its side slot of opposite sign to that blocker. The
side slot is then the common perpendicular of the
interior and the corresponding axis.

In the second row, equality at three bases requires
either all three labels or three entirely interior
bases. In the latter case the Qᵢ have union of size
three, so the three blocker signs have product one.
