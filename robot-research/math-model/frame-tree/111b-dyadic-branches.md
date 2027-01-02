# A dyadic tree must branch at a frame

Let X be a finite real ray system in dimension three. Take all
actual bases and complete each remaining perpendicular pair with
a dummy slot. Work at a valuation over 2 of the field generated
by all squared cosines of X. Assume its residue field is **𝔽₂**.
This includes rational squared cosines and the ramified √2 case.
There is no discreteness assumption. Frame points, distances and
ray subtrees S(x) are as in [111](111-denominator-distances.md).
Call a point **marked** if it carries at least one frame. Use the
minimal tree of marked points.

**Theorem, by hand.** At each marked point the tree has degree
at most three. For an uncolourable X there must be at least
**four marked points**, and some marked point of degree three
must use rays shared with other frames in **all three branches**.
In particular arbitrarily many frames along one path are safe.
A tripod with only the three leaves marked is safe too.

Here is a further necessary condition. At a marked point t
connect two of its branches if an original ray occurs in frames
in both of them. Call this the link at t. Then at least one
of the following holds for an uncolourable system.

1. Some link connects all three branches.
2. There are two or more marked points with nonempty links.

For exactly four marked points the tree is a star with a marked
centre. The link at the centre connects all three branches.
Each leaf shares rays with the centre, as well as rays **absent
from the centre** with at least one other leaf. In particular
there is an original ray x and a frame F for which **all three**
squared coordinates of x are integral and reduce to one.

The last conclusion about x and F also holds for any number of
marked points. This is complementary to the necessity of
denominators from [069](../valuations/069-monsky-at-the-angles.md).

## 1. Three directions at a marked point

For any frame at t the three slots have subtrees meeting
pairwise only at t. Each slot subtree S(e) has just **one**
initial direction at t in the ambient tree of 111. Indeed t
is at distance ε/2 > 0 from its path L(e), by the midpoint
description for perpendicular rays, where ε = v(2). Only the
direction towards that path can stay in S(e). These three
directions are distinct.

Every squared inner product between original or dummy slots is
in our field. One can eliminate dummy slots one at a time by
subtracting the other two squared coordinates from one. Extend
the valuation to the field used in 111. If t lies in S(x), x
has integral coordinates in any frame at t by (1) of 111.
Conversely, integral coordinates put t in S(x) by the common
point property of 111 §4. The coordinate residues themselves
lie in 𝔽₂ since their squares do. The norm condition gives
just four possibilities

    e₁, e₂, e₃, w = (1,1,1).

For a slot at t the last is impossible since it would have
no perpendicular unit vector among them. This is the proper
three-colouring of the local frames from 069.

These labels have a geometric meaning. For any slot e at t,

    S(x) follows the initial direction of S(e)
    exactly when x reduces to a vector with a 1 at that slot.

In fact the test is v(1−c(x,e)) > 0. A shared segment implies
this by 111 (6). Conversely, disjoint paths L(x), L(e) at gap
D < ε give an intersection containing a ball of positive radius
about the midpoint. Intersecting paths give a positive radius
ball around any common point. In either case the intersection is
connected, contains t, and contains a point different from t.
Equality of rays is immediate.

Thus the three directions do not depend on the choice of frame
at t. Every original ray used by a frame at t has one direction
there. More generally a ray reducing to eᵢ cannot have t in the
interior of its neighbourhood, since it misses the other slot
directions. At distance ε/2 from its path there is only one
direction back to that path. If an original ray occurs in two
different branches of t, its subtree contains t and starts in
two directions. It can only reduce to w, so it actually follows
all three slot directions locally and is **never used by a frame
at t**. In the subtree spanned by the frames using one fixed
ray, all their distinct points are leaves if there is more
than one.

## 2. There is no fourth direction towards a frame

Let t and u be distinct marked points. Take the orthogonal
transition matrix R between frames at them and divide by an entry
of smallest valuation, which is negative by 111 (2). The reduced
matrix M is nonzero with entries in 𝔽₂, since even the squares
of the ratios are in the intrinsic field and integral. Both
MᵀM and MMᵀ vanish.

Each nonzero column therefore has exactly two ones. Any two
different such columns have dot product one, so all nonzero
columns coincide. The same applies to rows. Thus the entries
attaining the full distance form **exactly** a two-by-two block.

If the direction towards u were different from all three slot
directions at t, every slot at t would attain the full distance
against at least two slots at u by the proof of 111 (2). This
contradicts the missing row. Consequently exactly one slot at
t follows the path towards u. Its row is the missing one. In
particular the tree degree at t is at most three. We make no
degree assumption at an unmarked point.

## 3. A sufficient test for colouring on the tree

Give each marked point three positions, labelled by its three
slot directions, including any unused ones. Each used position
leads into a component of the tree with **all** marked points
removed. Give each such component one bit, shared by every
position incident to it. Supply a separate bit for each unused
position. Require

* at each marked point exactly one of the three bits is one,
* at each marked point the bits on the endpoints of every
  link edge are equal.

These conditions suffice for a KS colouring. At t use the bit
of each ray's local direction. This selects exactly one slot
in every frame, allowing the dummy slot for an extra pair.
If the same original ray occurs at two marked points, both
endpoint directions of their path point along that path by
§1. At every intermediate marked point the path crosses a
link edge for this ray. Therefore its assigned bits agree
along the entire path. Any ray used nowhere can be set to zero.

Connecting marked points to the components as above still gives
a tree, with extra leaves for unused positions. If there are
no links, prescribe any of the three choices at one marked
point and work outwards. A single bit coming in never obstructs
exactly-one. If only one marked point has a nonempty link and
the link does not connect all three positions, start there
with zero on the two linked positions and one on the third.
This proves the stated link alternative. More generally one
can test the sufficient condition by sending possible bit sets
inwards from the leaves, testing at most three choices at each
marked point. Failure of this test alone does not certify KS.

For the branching claim, call a local direction used for
sharing if a ray of that colour at t occurs also at some other
marked point. If every marked point has a colour unused for
sharing, select one such colour at each point. Every shared
ray gets zero wherever it occurs, and this is a colouring even
without the bit test. Otherwise some marked point has three
different branches each containing a further marked point.
With exactly four marked points this forces the star, where
only the centre can carry a link. The other claims now follow
by §1.

## 4. At the ends of the tree

At a marked leaf of the tree, take the cut just inside its
incident edge. All original rays shared across that cut have
the **same** local colour by §1. Thus the induced system on
the leaf side permits both all-zero and all-one on the shared
rays. In a ray-critical KS system through 31 there are at
least **three** shared rays even at order 31. Indeed 111 §5
leaves only a possible two-cut with one side forcing both
terminals to one and the other forbidding that choice.
Neither can be this leaf.

Here is the star of 111 §6 in more detail. Use zero-based row
numbers after the header of the
[31-ray file](../../experiments/local-minimality/ck31.txt).
The three groups shared directly with the centre are

    {0,6,7,29,30},    {13,15,17,24},    {1,3,5,27}.

In addition each of the three leaves uses the very same four
rays {9,11,19,21}. All four reduce to w at the centre, where
none occurs in any frame. Each of them individually connects
the entire link there. The three leaves have six, four and
four exclusive rays. Thus the equality obstruction of §3
does occur, even several times over, in this example.
