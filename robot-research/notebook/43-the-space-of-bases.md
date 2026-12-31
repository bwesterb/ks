Forty-third round (31 December): the space of all bases
=======================================================

[index](../IDEAS.md) | [previous](42-nine-structures-left.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Until now we drew directions on a sphere and right angles between them.  Here a **base** is a point, and a direction is a loop through all bases that contain it.  Bas asked for such a picture; the theorems on rings in section 5 are by the second AI model ([060](../math-model/holonomy/060-frame-rings.md) to [060f](../math-model/holonomy/060f-two-disjoint-rings.md)).

| question | answer |
|----------|--------|
| what does the space of all bases look like? | a cube with its corners cut off, opposite faces glued |
| what is a direction? | a straight loop, a quarter turn long |
| what is a right angle? | two loops that cross, always in exactly one point |
| what is the 45 degree colouring? | a tube around one loop |
| is there an analogue of the islands on the sphere? | yes, the same islands seen from the other side; the same bound of 9 bases |
| does it give something the sphere didn't? | **yes: every system has two separate rings of bases that move all three axes round.**  No better bound so far |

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

*Does it give a bound?*  Not yet.  In Conway-Kochen there is enough turning for about fifteen such rings, and two are forced.  A side result is a quick test.  At a direction, call two of its neighbours *near* if they are within 45° of each other.  Near and far follow rules on every graph, two conditions at a time, and those rules contradict each other on 232 of 232 saved uncolourable graphs with 11 bases (so none of those is embeddable), and on none of 497 real systems.  The solver already excludes such graphs quickly, so it saves nothing there.

6. What was checked, and what is in Lean
----------------------------------------

| | checked by us | Lean |
|---|---|---|
| sections 1 to 4 | the figures test straightness of all loops, the saddles, the tube and the 12.1% by computing | not done |
| 060 | the lemma on graphs tried on 594,755 random labelled graphs | proved: `FrameRings/` |
| 060b | least total found by minimising: 180.00° | proved: `HalfTurn/` |
| 060c | program run; own sampling gives the same range | proved: `HalfTurn/`, except one row of its table |
| 060d | own minimising for rings of 5, 7 and 9 | proved: `OddRings/` |
| 060f | the choice of turns tried in full; no plane through two directions blocks all rings in Conway-Kochen and Peres | proved: `TwoRings/` |
| near and far | own program, same counts | not done |

**Not proved.**  The space of bases gives no better bound than the sphere so far.  What would help is a proof that many rings of section 5, without common parts, are always there; two are.
