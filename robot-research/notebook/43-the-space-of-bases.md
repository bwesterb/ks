Forty-third round (31 December): the space of all bases
=======================================================

[index](../IDEAS.md) | [previous](42-nine-structures-left.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Until now we drew directions on a sphere and right angles between them.  Here a **base** is a point, and a direction is a loop through all bases that contain it.  Bas asked for such a picture; the theorems on rings in section 5 are by the second AI model ([060](../math-model/holonomy/060-frame-rings.md) to [060g](../math-model/holonomy/060g-shortest-packing.md)).

| question | answer |
|----------|--------|
| what does the space of all bases look like? | a cube with its corners cut off, opposite faces glued |
| what is a direction? | a straight loop, a quarter turn long |
| what is a right angle? | two loops that cross, always in exactly one point |
| what is the 45 degree colouring? | a tube around one loop |
| is there an analogue of the islands on the sphere? | yes, the same islands seen from the other side; the same bound of 9 bases |
| does it give something the sphere didn't? | **yes: every system has two separate rings of bases that move all three axes round.**  No better bound so far |
| is there a cheaper rule for choosing the 1s than "nearest to p"? | hardly, for rules that look at one direction; and no rule at all can get below 1.75% per contact, now 3.11% (section 6) |

1. A cube without corners
-------------------------

Take one base to start from.  Every other base is reached from it by a rotation: an axis and an angle.  Draw it as an arrow along that axis, of length tan(angle/2).  A base has no first direction and no front, so 24 rotations give the same base; take the smallest.

Which ones are then the smallest?  Turning about one of the three axes makes sense up to 45°, because after that it is shorter to come from the other side, with two axes swapped.  That gives six faces, the *octagons*.  Turning about a diagonal of the cube makes sense up to 60°, because then all three axes have moved one place.  That gives eight faces, the *triangles*.  Leaving through a face you come back through the opposite one.

2. Directions are loops
-----------------------

![One loop, two loops that cross, and two that don't](../writeup/img/frame-space-loops.svg)

The bases that contain a direction v are found by turning about v; after 90° the same base is back.  So v is a loop of length 90°.  In this drawing it is a straight line, possibly in several pieces.

* Two directions at a right angle lie together in exactly one base: their loops cross once.
* Otherwise their loops never meet.  For directions at angle θ the shortest distance is the smaller of θ and 90° − θ.  So nearly equal directions and nearly perpendicular ones both have loops that nearly touch.

A graph is then a pattern of crossing loops, and a colouring a choice of loops: no two chosen ones cross, and through every base goes one chosen loop.

![The 31 directions of Conway and Kochen as 31 loops](../writeup/img/frame-space-ck31.svg)

3. All directions at a right angle to a fixed one
-------------------------------------------------

![The loops of all directions at a right angle to a fixed one: two saddles](../writeup/img/frame-space-saddle.svg)

Put the loop of the fixed direction along the z axis.  The loops of the directions at a right angle to it then fill exactly the two saddles y = xz and x = −yz.  They cross each other along the fixed loop and nowhere else: a base with two directions at a right angle to v contains v.

One saddle continues in the other after a quarter turn; after a half turn you are back, mirrored.  So together they are one closed surface, a Klein bottle that passes through itself along the loop of v.

4. The 45 degree colouring, and the islands
-------------------------------------------

Choose a direction p and give a 1 to every direction within 45° of it.

![The loops that get a 1, and the bases without a 1](../writeup/img/frame-space-cap.svg)

The distance of a base to the loop of p is the angle between p and the nearest direction of that base.  So a base has a 1 exactly if it lies within 45° of the loop of p: inside a **tube**.  At 45° the tube just touches itself through the glued faces, and wider tubes would give some bases two 1s.  What is left outside is one ring, with 3/√2 − 2 = 12.1% of the volume.

**Covering.**  Turning p moves the tube.  In a Kochen-Specker system some base lies outside it for *every* p.  On average 12.1% of the bases do, so there are at least 9 bases (8 × 12.1% is less than 1).

This is the covering of the sphere of [round 21](21-the-covering-conjecture.md), seen from the other side:

| on the sphere | in the space of bases |
|---|---|
| a base fails for the p in eight small triangles around its diagonals | for one p, the bases that fail form one ring |
| the triangles of all bases must cover the sphere | every such ring must contain a base |
| a triangle takes 12.1% of the sphere | the ring takes 12.1% of the space |
| island: a region of p where exactly one base fails | the positions of the ring in which it contains exactly one base |

![The islands of Conway-Kochen on the sphere](../writeup/img/islands.svg)

So the bounds for islands ([round 33](33-the-pattern-rule.md), [038](../math-model/islands/038-sharp-island-area.md), [039](../math-model/islands/039-harmonic-overlap.md)) carry over word for word, and nothing is gained: it is the same list of pairs (p, base), counted along the other side.  With 11 bases there are 1.33 failures on average, so exactly one base fails for at least two thirds of the p.

*Can another set of directions do better?*  In the space of bases one may move any pattern by any rotation, not only a tube.  Take any set of directions without two at a right angle, and give those a 1.  If it takes a share d of the sphere, a share 1 − 3d of the bases fails.  By a preprint from October 2026 ([IGP], see [literature](../writeup/literature.md)) d is at most 1 − 1/√2, which is the tube.  So **no covering of this kind can prove more than 9 bases**.  The better bounds use what one can repair after the failure.

5. What is new here: rings that move the axes
---------------------------------------------

Walk from base to base, each time turning about a direction the two have in common, and return to the first base.  It is the same base, but its axes may have changed places.

![Three rings of five bases: nothing moved, two axes swapped, all three moved](../writeup/img/frame-space-rings.svg)

A ring that stays inside the shape moves nothing.  Crossing one octagon swaps two axes; crossing one triangle moves all three round.  On the sphere this is invisible.

If no ring moved anything, one could name the axes of all bases first, second and third without contradiction, and "first gets a 1" would be a colouring.

> **Theorem ([060](../math-model/holonomy/060-frame-rings.md), by hand).**  In a smallest system there is a ring of bases, without repeated bases, that moves all three axes round.  This holds for every way of matching the axes of neighbouring bases.

> **Theorem ([060b](../math-model/holonomy/060b-half-turn.md), by hand).**  Such a ring turns by more than 180° in total.

For rings of five the total lies between 190.53° and 190.86° ([060c](../math-model/holonomy/060c-cycling-pentagons.md)).  Any odd ring of right angles has a price as well, if at each step you turn the direction you came from onto the one you go to: then the turns add up to more than 254.5° (180° × √2), whatever the length ([060d](../math-model/holonomy/060d-odd-rings.md)).

> **Theorem ([060f](../math-model/holonomy/060f-two-disjoint-rings.md), by hand, with a classical theorem on graphs).**  Every system has **two** such rings that share no direction and no base.  On each of them all turns can be taken the short way round, except possibly two turns next to each other.

The reason: take away all directions in any one plane, and a ring of directions and bases is always left.  Otherwise one could walk along what is left and choose the 1s one after another, each direction x getting a 1 with probability (p·x)², where p is at a right angle to the plane.  Two directions always lie in a plane, so no two of them block all rings, and by a theorem of Lovász there are then two separate ones.

The exception for two turns matters.  With only short turns, one ring is certain (060) and whether two are is open.  If one may fix in advance for every pair of bases which way to turn, a bad choice leaves only rings that all pass between the same two bases.

*How many are there really?*  In Conway-Kochen and in Peres there are **four** rings that move all three axes round, use only the shortest turns, share no direction and nowhere touch each other in the space of bases.  More than four without a shared direction do not fit.  In the system with 39 directions of [056c](../math-model/base-types/056c-a-rigid-cubic-example.md) five fit, if they may cross ([060g](../math-model/holonomy/060g-shortest-packing.md), by computer).

*Does it give a bound?*  Not yet.  Two rings are forced, and as the known systems have only four or five, counting separate rings will not give much more.  Rings would have to be allowed to overlap, and one would have to count what they cost together.  A side result is a quick test.  At a direction, call two of its neighbours *near* if they are within 45° of each other.  Near and far follow rules on every graph, two conditions at a time, and those rules contradict each other on 232 of 232 saved uncolourable graphs with 11 bases (so none of those is embeddable), and on none of 497 real systems.  The solver already excludes such graphs quickly, so it saves nothing there.

6. A cheaper wall?
------------------

![The loops that get a 1, and the bases without a 1](../writeup/img/frame-space-cap.svg)

Instead of a tube one can let **every** base choose a winner, for instance its direction nearest to p.  That cuts the space of bases into parts, with walls where the choice changes.  Then no base is left without a choice, but two choices can clash: two bases without a common direction, whose winners are at a right angle.  Call a right angle between two such bases a *contact*.

For "nearest to p" and a random p, a contact goes wrong with a chance of at most 3.11% ([044](../math-model/winner-contact/044-simultaneous-winners.md)).  In an uncolourable system something goes wrong for every p, so there are at least 33 contacts.  A rule with a cheaper wall would ask for more contacts.  Is there one?

First, what has to go wrong?  Two bases may choose differently about a direction they share, and that alone does no harm:

> **Theorem (by hand).**  Let every base of an uncolourable system choose one of its directions, in any way.  Then two bases without a common direction have chosen directions at a right angle, or there is a ring of at least five bases in which each has chosen the direction it shares with the one before.

*Proof.*  Say x beats y if a base containing both chose x.  If this never goes round in a circle, put all directions in one order in which the winner of every base is its highest.  Go through the winners from low to high, and give each a 1 unless a direction at a right angle to it already has one.  If every base gets a 1, this is a colouring.  Otherwise the winner y of some base B was refused because of a lower winner x of a base A, at a right angle to y.  Then A and B share nothing: a common direction would be at a right angle to both x and y, which makes y a direction of A, higher than its winner x.  If it does go round in a circle, take a shortest one.  Circles of two, three or four are impossible: two different bases share at most one direction, and two directions have only one common perpendicular.

A rule that ranks the directions, like "nearest to p", never gives such a ring.

So the price is set by the contacts, and there the answer is no:

* **A hard limit.**  Peres's system contains 13 bases that are uncolourable by themselves, with 57 contacts.  All 3¹³ ways to choose were tried, and each has a clash.  So no rule whatever has a chance below 1/57 = 1.75% at every contact, and this argument can never ask for more than 57 contacts.
* **Rules that look only at the angles to one direction p** gained at most about 2% over "nearest to p" in a numerical search.
* About 20% would be needed for the arrangements of 11 bases that are still open.  That is an estimate.

Rules that use a whole base as reference, instead of one direction, were not tried.

7. What was checked, and what is in Lean
----------------------------------------

| | checked by us | Lean |
|---|---|---|
| sections 1 to 4 | the figures test straightness of all loops, the saddles, the tube and the 12.1% by computing | not done |
| 060 | the lemma on graphs tried on 594,755 random labelled graphs | proved: `FrameRings/` |
| 060b | least total found by minimising: 180.00° | proved: `HalfTurn/` |
| 060c | program run; own sampling gives the same range | proved: `HalfTurn/`, except one row of its table |
| 060d | own minimising for rings of 5, 7 and 9 | proved: `OddRings/` |
| 060f | the choice of turns tried in full; no plane through two directions blocks all rings in Conway-Kochen and Peres | proved: `TwoRings/` |
| 060g | program run; own count for rings of at most 5, 6 and 7 turns gives the same 3, 3 and 4 in both systems | not done |
| near and far | own program, same counts | not done |
| section 6 | theorem read line by line; the 57 contacts and the 3¹³ choices counted with a second program | not done |

**Not proved.**  The space of bases gives no better bound than the sphere so far.  What would help is a way to count overlapping rings of section 5 together.
