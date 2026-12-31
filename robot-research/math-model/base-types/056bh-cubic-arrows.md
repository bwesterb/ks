# Following private cubic rays backwards

Take a ray-critical KS family of distinct real rays in dimension
three with T geometric bases, imposing all orthogonalities. A
private ray occurs in one basis, an ordinary ray in two. A
private ray of degree three has a unique extra neighbour outside
its basis. Draw an **arrow** from the cubic ray to that neighbour.
A **mutual** pair consists of two private cubic rays pointing to
each other.

**Results.** Follow arrows backwards, allowing a move between
private slots of a basis as explained below. At most **T−10**
bases can be reached from any target. At twelve bases, distinct
two-basis predecessor sets at nonmutual targets form a star or
a triangle, with at most three such sets. The graph on bases formed
by mutual pairs is a forest with at most **T−9** bases per tree.
At T = 12 a three-basis tree must be isolated from all other
arrows and all other bases in the sense of shared rays. The
remaining nine bases force zero on every slot of the tree outside
the four endpoints of its mutual pairs.

The direct incoming-arrow bound is
[058 §4](../neighbourhood-types/058-deleting-a-closed-neighbourhood.md).
See also [055e](../pentagon-types/055e-separated-targets.md)
for eleven bases and the two-step obstruction in
[056ac §1](056ac-directed-contacts.md). Here a single residual
system controls all predecessors and all possible roots of a
mutual tree.

## 1. Predecessors

For a target y mark bases in this order.

1. Mark the basis of every arrow pointing to y.
2. While possible, mark a new basis if it has an arrow pointing
   to any private slot of an already marked basis.

Never use y as an arrow source. The slot in step 2 need not
itself be cubic. Write P for the set of marked bases. If P is
nonempty, the bases outside P force y to one and

    |P| ≤ T−10.

For the proof designate one qualifying source in each marked
basis at the time of marking. The designated rays are independent.
A conflict between them would have to be a mutual pair, impossible
since targets other than y lie strictly earlier in the order.

In the residual system keep only the requirements of unmarked
bases and all perpendicular pairs. It is colourable by criticality,
since deleting one designated source loses just its own basis.
If y could be zero, set every ray outside the residual bases to
zero. In every missed marked basis select its designated source.
The only extra neighbour of this source is y or a private slot
of a marked basis. It is zero before restoration. Other selections
during restoration cannot conflict by independence. No source
belongs to any other basis. This colours the KS family, a
contradiction.

Thus y belongs to a residual basis and is forced there. Write
V for the union of residual bases, d' for degree on V and r'
for multiplicity in the residual list. Then for each z in V
perpendicular to y,

    |V| ≥ max(23,19+d'(z)),      T−|P| ≥ 9+r'(z).

These follow from [037b](../prescribed/037b-forced-one.md),
[037](../prescribed/037-horizontal-choice.md) and
[027c](../zero-arcs/027c-nine-required.md). In fact V has exactly
the residual bases since each omitted basis loses its private
source. In particular a mate of y has positive r', giving the
claimed bound.

At T = 12, if two bases are marked then all surviving neighbours
of y are private in the residual list. If both marks point directly
to y, **every** neighbour of y is private in the original family.
Each deleted basis already contains the unique neighbour of y
it can contain, namely its designated source. If instead only
one mark is direct, at most one neighbour of y can be ordinary,
and it must belong to the indirectly marked basis. That basis
cannot contain y. The second source is perpendicular to a
private slot w of the first basis. If the second basis contained
y, the first source, w, the second source and y would make a square
when w differs from the first source. When w equals the first
source, its only extra neighbour is y, whereas the second source
is different from y.

## 2. Following several targets at once

Call a target nonmutual if some arrow points to it and it
is not itself a source. This includes every target other than
an endpoint of a mutual pair, since a private cubic target
would have the incoming arrow as its only extra contact.

For any set S of nonmutual targets take the **union** P(S)
of their predecessor sets. This is exactly the marking
procedure of §1 starting with all direct arrows into S. The
restoration proof shows that the residual bases forbid zero
on all of S simultaneously. If S lies in one plane then

    |P(S)| ≤ T−9.

Indeed otherwise 027c allows selection of the normal to the
plane, adjoining it if needed. This gives all the prescribed
zeros. With S a pair and |P(S)| = T−9, both targets must occur
in the residual bases. An absent target could be switched off,
and the other could receive zero by
[057c §2](../type-costs/057c-one-and-two-terminal-table.md).
There must be at least twenty residual rays by
[051c](../connectivity/051c-sharp-two-zeros.md).

At T = 12 consider the distinct two-element predecessor sets
at nonmutual targets. Any two intersect since their union has
size at most three. A pairwise intersecting family of edges
forms a star or a triangle. Indeed given AB and AC any edge
avoiding A must be BC, after which no fourth edge is possible.

Even the star has at most three edges. Suppose it has at least
two, with centre A. No arrow can enter a private slot of A
from any other basis. Such a basis would have to belong to
every predecessor set containing A. For each distinct edge
AB pick one target witnessing it. A must either point directly
to that target or point into a private slot of B. These
arrows use different slots of A for different B. Direct targets
are distinct by construction. An indirect step into B cannot
also point directly to the target of an edge AC for C distinct
from B. In that case the target would be a private slot of B
and C would have to point directly to it, since no arrow can
enter a private slot of A. Thus B would have two incoming
arrows at that slot. Whenever B is marked for the first
target, C must then also be marked, a contradiction. This
proves the three-edge bound.

In the triangle case the same no-entry argument applies at
each of A,B,C. All three witnessing targets therefore receive
two direct arrows. On deleting A,B,C every colouring must
select at least two of these three targets, by the pair result
on each union. Each target can be zero by 057c §2, so the
other two can occur together. In particular the targets are
pairwise nonorthogonal.

## 3. Mutual pairs

Link two bases for each mutual pair between them. They are
disjoint since two bases sharing a ray have no further contacts
between different slots. There is at most one link between any
two bases by uniqueness of the common perpendicular. More
generally a directed cycle of three or more distinct bases is
impossible if each arrow goes to a private slot of the next
basis. Select the corresponding sources in missed bases after
colouring the remainder as in §1. No two sources conflict, as
that would require opposite arrows on the same step. Thus the
mutual graph is a forest.

Take any tree D of these links with d ≥ 2 bases. Put U equal
to the set of rays in its bases other than the 2(d−1) mutual
endpoints used on those links. After deleting the d requirements
**every ray in U is forced zero**, even when keeping it as a
variable outside all remaining bases.

Indeed suppose u in U can be selected. Root the tree at any
basis through u and orient its links toward the root. Set all
unused slots outside the remaining bases except u to zero.
In every missed tree basis choose its private source on the
link to its parent. The root is already hit. No parent uses
the reverse endpoint, and none of the endpoints is u, so the
same restoration proof applies. This is a contradiction.

Write R for the union of remaining bases. For every u in U,
using only R and u,

    T−d ≥ 9+r'(u),       |R ∪ {u}| ≥ 20 + [r'(u)>0].

The second bound uses [051e](../connectivity/051e-integer-forced-zero.md),
including its exclusion of bases through a forced zero at
twenty rays. The first is 027c again. As a leaf has two slots
in U, this proves d ≤ T−9.

## 4. Equality

At d = T−9 every ray in U disappears from the residual bases.
In particular no tree basis shares any ray with a basis outside
the tree. In the nine residual bases each u in U has at least
two neighbours, and those neighbours cannot all be given zero.
Otherwise one could select u. A single such neighbour could
always be given zero by
[057c §2](../type-costs/057c-one-and-two-terminal-table.md).
No member of U can itself be private cubic.

Each private ray a of the residual system needs an extra
neighbour in the residual system. Indeed a is nonorthogonal
to some u in U, since a leaf supplies two perpendicular members
of U whose unique common perpendicular is the deleted leaf
endpoint. Prescribe u at one on the eight other residual bases
by 027c. If a has no residual extra neighbour we could restore
its basis when missed, selecting a. This contradicts the forced
zero at u. In particular **no arrow enters the tree** from
outside, even at a shared slot. Its source would be private
with no residual extra neighbour.

If a has just one residual extra neighbour z, then **z avoids
all of U** in the sense of perpendicular contacts. For suppose
z is perpendicular to u in U. Then a cannot be perpendicular
to u as well. This would give a basis sharing a ray with the
tree. Prescribe u as before and restore a if necessary, since
z is unavailable. This again contradicts the forced zero.

For T = 12 and d = 3 write the tree as A—B—C. Only A,C may
share a ray. Thus the tree contributes nine distinct rays or
eight when the leaves share one. The residual nine bases force
zero on five or four distinct slots respectively. The two
slots at each leaf form a perpendicular pair.
