# An external pole misses seven bases from sixteen onward

**Hand bound at equality in the plane count.** Use all
perpendicularities and geometric bases of an uncolourable family
of N distinct real rays in dimension three. Fix an **external**
direction X. Suppose exactly six of the T bases avoid X⊥.
Call those six untouched and their rays anchors. Then

* if any anchor occurs in two untouched bases, **N ≥ 2T−1+e**,
* otherwise **N ≥ 2T+6−⌊(T−6+b)/2⌋**, where b counts
  horizontal rays of degree two on sides with both active
  members anchors, after ignoring rays outside all bases.
  In a ray-critical family b = 0.

Here e counts distinct anchors perpendicular to a ray in X⊥
without sharing a basis with it. The bounds need no
criticality assumption.

**Corollary.** On at most 30 rays with T ≥ 16, every external
pole has **at least seven untouched bases**. Use
[057zh](057zh-six-untouched-through-thirty.md) to start at six,
then either bound above. At T = 15 one needs at least 29 rays
for equality at six, with e = 0 on 29 and e ≤ 1 on 30.
Section 4 gives additional restrictions in the tight case.
This concerns planes whose normal is absent from the family.

## 1. Groups of at most two occurrences

Call rays in X⊥ horizontal and all other rays active. Each
of the T−6 other bases is a side (h,u,v) with one horizontal
h and two active rays. Two perpendicular horizontals have
common normal X, which is absent. Each active ray can be
perpendicular to at most one horizontal and belong to at most
one side.

Use the groups of
[051l](../connectivity/051l-quadrant-switches.md). Take the
active neighbours of each horizontal h as one group, merging
the two groups at a perpendicular horizontal pair. Keep the
group even if empty. Give each other active ray its own group.
Assign to a group the number of anchor occurrences there,
counting repetitions among the six untouched bases.

Every group has weight at most two. Indeed orient all active
rays towards X and project onto X⊥. In each group the projected
directions agree modulo 90°. Take the coordinate frame with
X vertical and its other two axes along these quarter turns.
An untouched basis contains at most one ray from the group.
Two rays with perpendicular projections cannot be perpendicular
since both vertical components are positive. Two perpendicular
rays projecting onto the same line have a horizontal common
normal, which would be the third member of their basis.
By the [frame lemma](../../notebook/23-sharper-rules.md), at
least four bases have all rays off all three coordinate planes,
since X is absent. These are untouched and miss the group.
This proves the weight bound.

## 2. At least four occurrences outside the double and opposite groups

Call a group of weight two a **double** when its two occurrences
have the same projected direction, and **opposite** when they
project in opposite directions. A repeated anchor forces a double.
All other positive groups are singles of weight one or adjacent
pairs of weight two. An adjacent pair requires two perpendicular
horizontals. Let d count occurrences in singles and adjacent pairs.

**Claim.** If there is a double then d ≥ 4.

Rotate the projected directions independently by group, just
enough to give all groups distinct directions modulo 90°.
Both active members of a perpendicular pair always have directed
separation strictly greater than 90° on the shorter path. This
remains true for sufficiently small perturbations.

For any four open quadrants avoiding the new directions on
their boundaries, the counts of anchor occurrences in the four
quadrants sum to 18 and are all at most five. Indeed a quadrant
gives independent active choices. Each side uses opposite
directions, while all active neighbours of its horizontal use the
same line. Give the horizontal zero when the quadrant contains
one direction on its line, one otherwise. At paired horizontals
the lines are perpendicular, so one gets zero and one gets one.
Empty groups cause no obstruction. This meets all sides and
respects all perpendicular pairs. Six occurrences in one
quadrant would therefore give a colouring.

Sweep the quadrants through 90°. At each crossing all occurrences
in one group move back by one quadrant. There are two types of
forced count vectors, up to cyclic shift.

* At a double crossing, both before and after the crossing the
  counts are **(5,5,5,3)**. The receiving quadrant must start
  at most three, using all the deficit from four fives.
* At an opposite crossing the counts on both sides are
  **(5,4,5,4)**. Both opposite receiving quadrants must start
  at most four.

The number d is even. If d = 0, all crossings have weight two.
Starting at a double, the counts remain of type (5,5,5,3)
until the next crossing, which therefore cannot be opposite.
Going once around, all groups of positive weight are doubles.
Then every count is even, a contradiction. If d = 2 and the two
occurrences are adjacent in one group, each opposite pair of
quadrants has odd total. This also precludes a double.

There remain two singles. At either kind of weight-two crossing,
the opposite pairs of quadrants have even totals. Both singles
must therefore occupy quadrants of the same parity. Their
relative parity toggles exactly at the two single crossings.
Consequently **all** weight-two crossings occur in just one
interval between the singles, viewed cyclically modulo 90°.
Within that interval a double and an opposite crossing cannot
both occur, since their two required count types differ.
Thus all weight-two groups are doubles. Two singles can make
at most two quadrant counts odd, contradicting the four odd
counts at a double crossing. This proves the claim.

## 3. Paying for the four occurrences

Let h be the number of horizontal rays. Among anchors with no
horizontal neighbour let r₁,r₂ count those occurring once and
twice respectively. Index the groups with horizontal labels by i.
Write hᵢ ∈ {1,2} for the number of labels in the group and gᵢ
for its anchor weight. Then

    18 = r₁ + 2r₂ + Σ gᵢ,
    N ≥ 2(T−6) + h + e + r₁ + r₂.

The second count uses all active side options, which are distinct,
then all horizontal rays and the anchors outside every side.
Thus

    2(N−2T+3−e) ≥ r₁ + Σ (2hᵢ−gᵢ) ≥ d.

Indeed each single costs at least one, and an adjacent pair costs
two because hᵢ = 2. The claim proves the first bound.

When no anchor repeats there are eighteen distinct anchors.
Let u count those also used as active side options. Consider
the surplus u−h by group. It is
nonpositive for a paired group or a group with fewer than
two such anchors. A positive contribution must therefore be
one, at an unpaired horizontal with two anchors in its sides.
If the anchors occur in the same side and there is no further
side there, the horizontal has degree two. Indeed any extra
neighbour would have to be active and outside the bases, or
an anchor over the group limit. Ignore rays outside all bases
when counting b. Otherwise each positive contribution needs
at least two sides. Thus 2(u−h) ≤ (T−6)+b. Now

    N ≥ 18 + 2(T−6) + h − u

gives the second bound.

A counted horizontal with just its two mates can be removed
without losing uncolourability. Restore it at one if neither
mate is selected, zero otherwise. The b removals together
lose just b bases, even if some rays outside all bases were
discarded first. At N ≤ 30, if b > 0 then T−b ≥ 13 by
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md)
since at most 29 rays remain. Thus for T ≥ 13 we have
b ≤ T−13, giving N ≥ T+16 in this disjoint case through 30.
In particular six untouched bases at T ≥ 15 through 30
must have a repeated anchor, as needed in the corollary.

## 4. The tight case

Suppose now that some anchor repeats, N = 2T−1, and the family
is ray-critical. Then e = 0 and d = 4. Equality in the charge
for d shows every paired group has precisely two occurrences
in adjacent slots. Thus its two horizontals each have one
anchor as a side option, occurring once among the untouched
bases. There are q ≤ 2 such groups.

Every unpaired horizontal has no extra neighbours, since
e = 0 and all rays are covered. It must occur at least twice
and have at least two shared mates by
[046f §1](../winner-backup/046f-both-mates-and-high-rays.md).
These can only be anchors in its sides. Hence every unpaired
horizontal has two different anchors as options, each occurring
once in the untouched bases. Write a for the number of these
unpaired horizontals.

Consequently exactly 4−2q anchor rays are private, all without
a horizontal neighbour. Every repeated anchor among untouched
bases has no horizontal neighbour either. If p counts these
repeated anchors, the eighteen occurrences give

    18 = (4−2q) + 2p + 2a + 2q,       p+a = 7.

At T = 15, N = 29 there are nine sides, so 2a+2q ≤ 9.
Also p ≤ 6. Indeed the graph on the six untouched bases,
joining two meeting in an anchor, is simple of girth at
least five. A triangle of three joining rays would force
the three bases to coincide, and a square violates uniqueness
of a common perpendicular. With degree at most two this
suffices. With
degree three, choose such a vertex. Its neighbours are
independent and only two vertices remain, each adjacent
to at most one neighbour and possibly to the other.
In particular

    q ≤ 2,      3+q ≤ p ≤ 6,      a = 7−p.

With q = 0 one further has a ≥ 3 by
[057zk](../large-stars/057zk-two-large-stars.md), since two
horizontals alone cannot carry all nine sides. Thus the
only possibilities without paired horizontals are

    (p,a) = (3,4) or (4,3).
