# Two rays together miss at least six bases through order thirty

**Theorem, computer-assisted.** In an uncolourable family of at most
30 distinct real rays in dimension three let T count all geometric
bases and r(x) count those at x. Then

    r(x) + r(y) ≤ T−6             for any distinct rays x,y.

In particular **at most one ray occurs four times at T = 13**.
More generally any ray occurring T−9 times forces every other
ray to occur at most three times. The inequality for perpendicular
rays is already in
[056e](../base-types/056e-seven-through-thirty.md). Here the
new case is nonorthogonal rays.

The stronger local result uses the projected signs of
[057zf](057zf-six-untouched-bases.md) with arbitrary sharing. For any
direction X occurring in at most two geometric bases, **at least
six bases** survive deleting X and every ray perpendicular to it. This includes
X outside the family. We call the surviving bases untouched.
Impose every perpendicular pair and every geometric base, even
if some constraints were omitted originally. No criticality is
needed for either result.

Indeed suppose x,y are nonorthogonal and their bases leave only
five others, or fewer. Take their common normal X. Any base on x
or y is touched by X. By [024d](../single-centre/024d-five-untouched.md)
if X is present, and by §1 if X is external, at least five bases
are untouched. So every base on X must be a base on x or y.
At most one such base can contain each of x,y, giving r(X) ≤ 2 and a
contradiction to the local result.

For neighbours x,y call them mates if they occur in a common base
and an extra pair otherwise. A private ray occurs once, a shared
ray at least twice. Put

    k(x) = Σ over mates y of (r(y)−1) + Σ over extra neighbours y of r(y).

The local result gives **r(x)+k(x) ≤ T−6** when r(x) ≤ 2.
Indeed k(x) counts the bases missing x but containing a neighbour,
since two such neighbours would complete a base with x.

## 1. Critical reduction and the external case

Pass to a ray-critical uncolourable subset, imposing all the induced
constraints. This can only decrease the number of untouched bases at
X. Write n, T for the size and base count of this subset. Each
ray occurs in a base. Use the following facts.

* T ≥ 12 by [056x](../base-types/056x-twelve-through-thirty.md).
* At any member x, the perpendicular degree d and multiplicity obey
  d(x) ≤ n−19 and r(x) ≤ T−9 by
  [030c](../active-extension/030c-eighteen-nonorthogonal.md)
  and [027c](../zero-arcs/027c-nine-required.md).
* Every private ray, and every shared ray with at most one shared
  mate, has an extra neighbour by
  [046f §1](../winner-backup/046f-both-mates-and-high-rays.md).
  In particular d(x) ≥ 3.

Call rays perpendicular to X horizontal. All other rays except X
are active. Horizontals form q perpendicular pairs. Write
a for the number of unpaired horizontals. Call a base missing X
a side if it has one horizontal and two active options. Otherwise
it is an untouched triple. Two perpendicular horizontals have
common normal X, whether present or absent. An active ray has
at most one horizontal neighbour by uniqueness of the common
perpendicular with X. Thus an active ray can belong to at most one side.

**For a ray-critical family of any order, if X is external and
there are five untouched triples then n ≥ 2T+7.** Here is a short deduction using
the [frame lemma](../../notebook/23-sharper-rules.md). It also
applies if X was in the original family but outside the critical
subset.

For every orthogonal frame through X, at least four bases have
all three rays off all three coordinate planes, since X is absent.
These are untouched. Choosing a frame that puts a member of one
untouched triple in a coordinate plane gives at least five untouched
triples in total. At equality these five use fifteen distinct
rays, called anchors. Indeed a repetition would let a single plane
exclude two of the five.

Count u anchors that are side options. A pair of perpendicular
horizontals can supply at most one such anchor. The frame consisting
of these two horizontals and X excludes every untouched triple
containing such an option. It excludes at most one. Furthermore
one untouched triple cannot use two options on these lines.
Two on the same line would force their common horizontal into
the triple. Two on different lines would have perpendicular
horizontal projections and nonzero vertical components, so
could not be perpendicular.

An unpaired horizontal h supplies none. Complete h and X to a
frame as before. At most one anchor can be perpendicular to h.
Two such anchors in one untouched triple would force its third
ray to be h. If the unique anchor were a side option, h would
have no extra neighbour and at most one shared mate. Indeed all
other active neighbours of h can occur only in their sides through
h. This contradicts criticality. Thus u ≤ q.

At least two horizontal groups are needed, counting each pair as
one and each unpaired horizontal as one. Otherwise one frame
would meet all sides, leaving only five bases disjoint from the
frame, contrary to [056](../base-types/056-six-after-deleting-a-basis.md).
Since there are T−5 sides, we get

    n = 15 + 2q+a + 2(T−5) − u ≥ 2T+5 + q+a ≥ 2T+7.

At n ≤ 30 this is impossible since T ≥ 12.

**Now X is in the critical family.** We have 1 ≤ q = r(X) ≤ 5
since each base at X uses two distinct neighbours of X and these
pairs are disjoint.
Our local theorem needs only q = 1, 2. The reduction and checker
cover q up to five so the same test can be used at higher multiplicities.
By [024d](../single-centre/024d-five-untouched.md) at least
five bases are untouched. Assume exactly five, leaving L = T−q−5
sides. Again call the rays of the untouched triples anchors. Use the groups of
[051l](../connectivity/051l-quadrant-switches.md).
Take the active neighbours of each horizontal as one group, merging
the two groups in a horizontal pair. A ray with no horizontal contact
forms its own group. We count the fifteen occurrences in untouched
triples, including repetitions. The weight of a group is its number
of occurrences.

* At most two anchors repeat, each twice in a separate paired group
  of weight five. Write p for their number.
* An unpaired horizontal has at most one anchor neighbour. A paired
  group has weight at most five.

These conclusions follow from 051l since X cannot receive zero.
Let u count options that are anchors. Then

    n = 16−p + 2q + a + 2L−u,         T = 5+q+L.                (1)

## 2. Reducing the side list while preserving impossibility at X zero

Keep all paired horizontals and their sides. For an unpaired Y
with no anchor, delete Y and its sides. If Y has the anchor z,
keep just those sides at Y missing z, and keep Y only when such
a side remains. In all cases erase the unused active options.

This preserves the impossibility of X zero. To extend, select
a removed Y with no anchor. With an anchor z, select Y exactly
when z is unselected. Even if Y was kept and previously unselected,
we may switch it on when z is unselected by erasing the other
active neighbours of Y. Each such neighbour belongs to a single
side at Y. Give the erased options of omitted sides zero. This
is the reduction in [057zf §3](057zf-six-untouched-bases.md)
with no limit on the number of sides.

Let N, B be the numbers of remaining rays and bases. Equation (1)
continues to hold with the reduced counts. Every omitted side
costs at least one distinct erased active ray. If no unpaired
horizontal was kept, any omission costs at least two rays, since
a horizontal must also have been erased. In particular

    B ≤ T ≤ B+30−N.

Every retained horizontal Y now satisfies

    N ≥ 23,        d(Y) ≤ N−19,        r(Y) ≤ B−9

in the reduced family. The first two bounds are
[037b](../prescribed/037b-forced-one.md) and
[037](../prescribed/037-horizontal-choice.md).
The third follows by trying Y at one by 027c, since that would
give X zero. With p = 2 there must be at least six retained
horizontals. Use [051p](../connectivity/051p-two-repeated-rays.md),
[051q](../connectivity/051q-five-neighbours.md) and
[051r](../connectivity/051r-separated-repeats.md) on the reduced
family, which still has all geometric pairs and bases on its rays.

No paired horizontal loses any neighbour, base or shared mate
during this reduction. Indeed all active neighbours of paired
horizontals are anchors or options in their own sides. All bases
there are retained. The other bases of a shared active mate must
be untouched triples. Thus the restrictions at the end of §1
continue to hold for paired horizontals.

## 3. Generating groups and sides

Use the order of [057zf §2](057zf-six-untouched-bases.md). Orient
active rays towards X and project them to the horizontal plane.
A group has one residue modulo a quarter turn. Order the groups
by residue, using the small perturbations allowed there. In this
order a group of weight s takes s consecutive positions among
the fifteen occurrences. The positions, starting at zero, have
quadrants equal to their indices modulo four. The proof in 057zf
uses the unique quadrant missed twice. It still works with empty
paired groups and with any number of groups. A paired group of
weight zero gets no positions. Name its two lines so they use the
parities of the next position and its successor, in that order. An untouched triple uses three different groups
with successive quadrant increments of one in increasing order.

[The generator](more_orders.py) tries q paired groups of weights
from zero through five, distributing the remaining singleton
positions into the q gaps. It keeps one cyclic order of these
weight and gap data up to rotation and reflection. In the reflection
a weight is followed by the gap that originally preceded it.
Within each order, partition the positions into triples with the
same tie convention as 057zf at the ends of a weight-five group.

A weight-zero or weight-one paired group needs **both horizontals
to have sides**. Indeed a horizontal with no anchor cannot be
private. It has no extra neighbour, so it needs at least two
shared mates. Its options on sides are all private. Thus X and
the opposite horizontal must both be shared. This proves the
assertion and accounts for the generator’s preliminary cost of
four or three fresh active rays respectively.

[The checker](more_sweep.cpp) makes the following choices.

* Merge any subset of at most two eligible pairs of equal-quadrant
  anchors in weight-five groups.
* At each paired horizontal, the anchors occupy the two opposite
  slots on its line. They number at most three. Choose at most
  one pair of opposite anchors for a side, any subset of the
  remaining anchors for sides with one fresh option each, and
  any number of further sides with two fresh options each.
  These choices use disjoint options.
* At every singleton position outside paired groups choose how
  many retained sides, if any, to put on an unpaired horizontal
  with that anchor neighbour. A positive number costs one
  horizontal plus two fresh options per side.

Give the options of a side opposite projected directions in the
specified line. The line labels and residues now fix all required
orientations for the sign rules of
[057zd §3](057zd-five-untouched-bases.md).

## 4. A compulsory chain between moving groups

The additional test here comes from
[051n §4](../connectivity/051n-winding-number.md).
A group is **moving** if its weight s is 1, 2, 3 or 5. All other
groups are stationary. A group starting after the first i positions
has two distinguished slots numbered modulo four,

    incoming i,             outgoing i+s−1.

This convention also specifies the slots for s = 0 or 4.
A slot contains **all** active rays in the group at that quadrant,
including side options.

With two or more moving groups, 051n forces a cycle of actual
perpendicularities between groups, visiting all moving groups
and possibly some stationary ones in increasing cyclic order of
residue. The edge into a moving group uses the first of its run
of heavier slots. The edge out uses the last. These are exactly
the two slots displayed above. A weight-five group has a run
of length one and the two indicated slots coincide. These residue
orders are strict on moving groups by 051n. Stationary groups
have two perpendicular horizontals, so their residues are distinct
from every other group’s by the definition of the groups.

Each step between groups turns by a quarter turn plus the
positive residue gap. Thus it increments the quadrant by one,
or by two at the wrap back through the initial cut. At a visited
stationary group, 051n says the outgoing slot is one quarter
turn before the incoming slot. This proves the displayed formula
for all visited stationary groups by following the cycle from a
moving one. At the wrap the position count restarts after fifteen
occurrences, consistent with the extra quadrant increment.

For each consecutive pair of moving groups, take all the stationary
groups between them. Split the whole interval in **every** way into
two sets with the first moving group in the first set and the last
in the second. Some edge of the cycle goes forward from the first
set to the second. Require at least one such contact from an outgoing
slot to an incoming slot. Each split therefore gives a short list
of possible edges, one of which is compulsory. At most one moving
group means we impose no cycle test.

## 5. Searching for the blocking edges

Start with the bases and all contacts with the horizontals.
Reject squares and any extra triangle. The family on the reduced
rays is induced. All additional edges are between actives of
different groups, since an orthogonal active pair in one group
would complete a side with its horizontal.

For a lower bound D on final degree, use the larger of three
and the current degree.
On the reduced bases compute R and K by the formulas for r and k.
The following inequalities are necessary, with U = B+30−N.

    D(i)+D(j)+D(l) ≤ 18           on a base,
    D(i)+D(j) ≤ 15                on any perpendicular pair,
    R(i) ≤ U−9,                   R(i)+K(i) ≤ U−5.

The first two follow from 047f, including when a pair becomes
part of a base on restoring missing rays, since the third degree
is then at least three. The last two follow from 027c and 024d.
The count R+K is just the number of already touched bases and
cannot decrease. A possible extra active edge ij already requires

    R(i)+R(j)+max(K(i),K(j)) ≤ U−5.

Indeed the bases on j were untouched by i unless a path of length
at most two already joined them. An edge completing such a path
is excluded from consideration. When N = 30, no side was dropped.
Require an extra neighbour at every active ray specified in §1
that does not yet have one.

Use the search of 057zf. A row is a list of possible additional
edges of which at least one must be present. The cycle tests and
extra-neighbour requirements are rows. For X zero try one member
of each horizontal pair and one ray per untouched triple, respecting
the initial edges. At an unpaired horizontal use the rule of §2.
For each side still unhit choose a fresh option. All anchors
already have their values. When N = 30, or N = 29 with no
retained unpaired horizontal, also try X one. Here there is no
omitted side, and every horizontal must take zero.

Each such selection needs a blocking edge among its selected
active rays. Add the row of possibilities. Stopping collection at
15,990 rows can only weaken the test. The first pass of 057zf
uses forced signs along perpendicular walks of length three. Run
this on the initial rows, then with the X-zero rows, then also
with the X-one rows where applicable. Finally use the stronger
three-neighbour sign propagation.

[The additional checker](more_intervals.cpp) reruns any surviving
forms with the degree and untouched-base inequalities updated on
each branch. When all rows are hit, apply the depth-one test of
[squared_intervals.hpp](../squared_intervals.hpp) to the current
graph of compulsory edges. This allows unlisted edges. It uses
squared inner products, including the three-edge walk identity

    |a·b|² = (1−|a·j|²)(1−|i·b|²)

for unit representatives along a perpendicular walk a,i,j,b with
four distinct entries. The identity follows by resolving a,b
along the orthonormal frame i,j,i×j. The test only rejects when
the closed interval bounds have become impossible in every
branch.

## 6. Reproduction for one or two bases at X

Run in this directory with assertions enabled. The first checker
writes remaining forms to standard output and counts to standard
error. The second takes the remaining forms as input.

```sh
g++ -std=c++17 -O3 -march=native more_sweep.cpp -o /tmp/ks-more
g++ -std=c++17 -O3 -march=native more_intervals.cpp -o /tmp/ks-more-iv
python3 -B more_orders.py > /tmp/ks-more.orders
for q in 1 2
do
    /tmp/ks-more "$q" < /tmp/ks-more.orders > /tmp/ks-more.left
    /tmp/ks-more-iv < /tmp/ks-more.left
done
```

| q | Order records | Forms with p = 0 | p = 1 | p = 2 | To extra checker | Interval leaves | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 572 | 1863248 | 418187 | 0 | 0 | 0 | 0 |
| 2 | 8114 | 42256269 | 10476581 | 390740 | 158 | 549 | 0 |

All forms fail. This excludes exactly five untouched triples at X
in the critical family when X occurs once or twice. Passing to the
critical family could only decrease multiplicity at X, so this
and §1 prove the local result and hence the pair bound.
