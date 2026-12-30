Fortieth round (30 December): one group for space and colours
=============================================================

[index](../IDEAS.md) | [previous](39-rings-of-five.md) | [next](41-thirteen-structures-left.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

The question was whether one object could hold all information at once: every placement in space and every colouring.  There is one.  A *placement* gives every ray of the graph a line in space, so that all right angles of the graph are right angles.
To each graph belongs a group, and placements and colourings are the ways to send that group somewhere.
This page explains it with proofs.  It is a new way to look for us, not a new result: an agent found nothing it proves about systems that we could not prove before (section 8).

1. In short
-----------

Replace every direction by the **half turn** about it: turn space by 180 degrees with that direction as the axis.

![Two half turns about perpendicular axes, one after the other, give the half turn about the third](../writeup/img/half-turns.svg)

For a base a, b, c this gives simple rules.  Each half turn done twice does nothing, and the three after each other do nothing.
Now forget space and keep only these rules.  What remains is a group that depends on the graph alone.

![One group, with arrows to the rotations of space, to three half turns, and to +1 and -1](../writeup/img/one-group.svg)

| what we look for | send the group to | condition |
|---|---|---|
| a placement in space | the rotations of space | no half turn becomes "nothing" |
| a colouring with three colours | "nothing" and the half turns about three perpendicular axes | no half turn becomes "nothing" |
| a colouring with 0 and 1 | +1 and −1 | no base becomes +1, +1, +1 |

2. The group
------------

**First complete the graph.**  A right angle a, b that lies in no base gets an extra ray, perpendicular to both, so that it becomes a base.  In space that ray exists, and it changes nothing about colourings: if a and b are not both 1, the extra ray gets the colour that is missing.
With n rays, T bases and E right angles outside bases this gives n + E rays and T + E bases.  Conway-Kochen: 31 rays, 17 bases and 20 other right angles become 51 rays and 37 bases.

**The group G.**  One generator h_v for every ray v, with two kinds of rules:

 * h_v h_v = 1 for every ray;
 * h_a h_b h_c = 1 for every base a, b, c.

Here 1 is "do nothing".  The second rule says h_a h_b = h_c.  Since h_c h_c = 1 it follows that h_a h_b = h_b h_a: in a base the order does not matter.  So each base gives the four elements 1, h_a, h_b, h_c, known as Klein's four-group.
Rays that share no base have no rule together.  All information of the graph is in how these small groups share elements.

A *map* below means a map that respects multiplication (a homomorphism).  To give one, choose an image for every h_v such that the two kinds of rules hold.

3. Placements in space
---------------------

> **Theorem 1.**  Placements of the graph in space, where rays without a right angle may coincide, are the same as maps from G to the rotations of space for which no h_v becomes 1.

*From a placement to a map.*  Send h_v to the half turn about v.  Twice is nothing.  For a base take its rays as axes: the half turns change the signs (+,−,−), (−,+,−) and (−,−,+), and together they change nothing.

*From a map to a placement.*  Let H_v be the image of h_v.  It is not 1, but twice is 1, so it is a half turn: a rotation by an angle that doubles to 360 degrees.  A half turn has one axis; take that as the ray v.
For a base a, b, c: H_a ≠ H_b, for otherwise H_c = H_a H_b = 1.  Also H_a and H_b commute.  So H_b sends the axis of a to itself.  A half turn does that only with its own axis and the lines perpendicular to it.
The axes are different because H_a ≠ H_b, so they are perpendicular.  The same holds for the other pairs.  ∎

A placement with all rays different needs one more condition: different rays of the graph get different axes.  So **embeddable** means: a map to the rotations in which all h_v stay different from 1 and from each other.

4. Three colours
----------------

Let V be the group of 1 and the three half turns i, j, k about three perpendicular axes.  So i j = k, and so on.

> **Theorem 2.**  Colourings with three colours, different at every right angle, are the same as maps from G to V for which no h_v becomes 1.

*Proof.*  Give the colours the names i, j, k.  In a base the three images are not 1 and multiply to 1.  In V that happens only for i, j, k in some order: two equal ones multiply to 1, and then the third would be 1.
So a base has three different colours.  Every right angle lies in a base of the completed graph, so its two rays differ.  Conversely three different colours in every base satisfy the rule.  For an extra ray take the third colour.  ∎

**V is a part of the rotations of space.**  So by theorem 1:

> A colouring with three colours *is* a placement in space: put all rays of one colour on the same axis.

In steps:

 1. Take any three perpendicular lines in space.
 2. Put all rays of the first colour on the first line, those of the second on the second, and of the third on the third.
 3. Rays at a right angle in the graph have different colours, so they are on different lines, at a right angle.

All rays of the graph then lie on three lines.  This has nothing to do with a placement where all rays are different, which the graph may also have or not have.  It does not count as embeddable, because different rays coincide.

This explains [round 39](39-rings-of-five.md).  The rules for squared cosines, such as the rings of five, stay true when rays coincide.  So they can never exclude a graph with three colours.  To exclude such a graph a test must use that different rays are different.

5. Colourings with 0 and 1
--------------------------

> **Theorem 3.**  Colourings with one 1 in every base and no right angle between two 1s are the same as maps from G to +1 and −1 for which no base becomes +1, +1, +1.  Colour 1 is +1 and colour 0 is −1.

*Proof.*  In a base the three signs multiply to +1, so they are +1, +1, +1 or one +1 and two −1.  The first is forbidden, the second is one 1 and two 0s.
For a right angle outside the bases: if both rays were 1, the extra ray would be +1 as well, which is forbidden.  In the other cases the extra ray gets the product.  ∎

Without the condition the maps are easy.  Write 0 for +1 and 1 for −1: then every base says that three numbers add up to an even number.  These are linear equations modulo 2, and their solutions form a space.
The number of maps is therefore 2^d, where d is at least (n + E) − (T + E) = **n − T**.

| graph | rays n | bases T | n − T | d | maps 2^d | colourings |
|---|---|---|---|---|---|---|
| two bases that share a ray | 5 | 2 | 3 | 3 | 8 | 5 |
| the graph with 12 rays of round 39 | 12 | 6 | 6 | 6 | 64 | 8 |
| Conway-Kochen | 31 | 17 | 14 | 14 | 16,384 | 0 |
| Peres | 33 | 16 | 17 | 17 | 131,072 | 0 |

So "no colouring" becomes: **every solution of the linear equations is +1, +1, +1 at some base.**  For Conway-Kochen one can go through all 16,384:

![How many of the 16,384 sign choices of Conway-Kochen have 1, 2, 3 or more bad bases; none has 0](../writeup/img/bad-bases.svg)

The average number of bad bases is exactly a quarter of the bases, here 37/4: of the four possibilities for a base one is bad.
(That needs the two signs of a base to be free of each other.  They are for each of these graphs.)

**From three colours to two.**  Send i to +1 and j, k to −1: this respects multiplication.  So each of the three colours, taken as 1 with the others as 0, is a colouring with 0 and 1.  The other way needs two colourings that fit: two maps to ±1 that together are never (+1, +1) at a ray.

6. What a system is in this language
------------------------------------

> A **Kochen-Specker system** is a graph whose group can be sent to the rotations of space with all h_v different and not 1, while each map to +1 and −1 makes a whole base +1.

Two things we already used turn out to be about this group.

**Squared cosines.**  Write H_v as a matrix with three rows.  The sum of its diagonal, the *trace*, is −1 for a half turn.  For two half turns

    trace(H_v H_w) = 4 cos²(v,w) − 1,

because one after the other they give a rotation by twice the angle between the axes.  For a base the matrices add up: H_a + H_b + H_c = −1, minus the matrix of "nothing".  Multiply by H_v and take the trace:

    (4c(v,a) − 1) + (4c(v,b) − 1) + (4c(v,c) − 1) = 1,   so   c(v,a) + c(v,b) + c(v,c) = 1.

That is the rule for a ray and a base.  So all squared cosines together are one function on the group: the trace.  Such a function has a strong property, it is *positive*: the matrix of trace(H_v H_w), over all v and w, has no negative eigenvalue.
That is a rule we had, in another form, in [embeddability](../writeup/embeddability.md), section 2.  Products of three or more half turns should give further rules.

**Whole-number rays.**  For a ray with whole coordinates take |v|², the sum of squares.  In a base the product of the three is a square: it is the square of the volume of the box they span.
So for every prime p the rule "+1 if p divides |v|² an even number of times, −1 if odd" is a map from the group to ±1.  It is a colouring if no base is even three times.
In mathematics this is the *spinor norm*.  Our colouring by odd and even coordinates ([arithmetic](../writeup/arithmetic.md)) may be a relative of it; we have not worked that out.

7. The group of a system
------------------------

Here G is the group of a Kochen-Specker system and H its image: the rotations of space that the half turns of the real rays generate.

> **Theorem 4.**  H is dense: every rotation of space is as close as one likes to an element of H.

*Proof.*  Take all limits of elements of H; this is a closed group of rotations.  Such a group is finite, or it keeps one axis fixed, or it is the whole rotation group.
In the first two cases the axes of its half turns have a colouring, and then so has the graph:

 * *One fixed axis z.*  The half turns are about z and about horizontal axes.  Three horizontal axes are never a base, so every base contains z.  Colour z with 1 and the rest with 0.
 * *Finite.*  The group is cyclic, dihedral, or the rotations of a tetrahedron, a cube or an icosahedron.  The first two keep an axis fixed.  A tetrahedron has 3 half turns, one base.  A cube has 9 and an icosahedron 15; both sets have a colouring with three colours (checked).  ∎

So a system never fits inside a small symmetry group.  What follows:

| property | the image H | the abstract group G |
|---|---|---|
| size | infinite; contains two elements without any relation (a theorem of Tits) | the same |
| centre | trivial: what commutes with H commutes with all rotations | inside the kernel of the map to H; not known to be trivial |
| normal subgroups | none that is finite, commutative or solvable, except the trivial one | the kernel is one |
| largest commutative quotient | a product of groups of two elements | exactly d of them, d ≥ n − T |
| commutator subgroup | dense too | index 2^d |
| irreducible characters | one in every odd dimension 1, 3, 5, …, from the rotation group | at least these; those of dimension 1 are the 2^d sign choices |

The normal subgroups of H: the limits of one form a closed normal subgroup of all rotations, and only two exist, the trivial one and everything.

**Minimal systems.**

 * *A right angle outside the bases that is needed:* some sign choice is bad there and nowhere else.  It is the colouring without that right angle, with both rays 1.
 * *A base that is needed:* not so.  The colouring without the base may have three 0s there.  The signs then multiply to −1, and it is no map of G, only of the group without the rule of that base.

| | Conway-Kochen | Peres |
|---|---|---|
| sign choices with exactly one bad base | 88 | 448 |
| right angles outside bases that are the only bad place for some choice | 20 of 20 | 24 of 24 |
| bases of which that is true | 4 of 17 | 4 of 16 |
| bases whose removal gives a colouring | 17 of 17 | 16 of 16 |
| half turns that differ in the commutative quotient | 31 of 31 | 33 of 33 |
| order of the next quotient (class 2) | 2^68 | 2^113 |
| order of H modulo 7 | 336 | 336 |
| pairs of rays whose product has infinite order | 350 of 465 | 348 of 528 |

**G is larger than H.**  Take a ray v and rays a, b, c perpendicular to it.  In space h_a h_b and h_a h_c are turns about v, so they commute.  In G they need not:
in both systems they do not commute in the class-2 quotient, at all 27 rays with three or more bases (added ones included).

![Three rays perpendicular to v: their products are turns about v and commute in space, but not in the group](../writeup/img/one-axis.svg)

So space has a law that the group misses: *all turns about one axis commute*.  With that law added for every ray one gets a smaller group G′, and every placement is still a map of it.
**The law alone excludes nothing**: in all graphs an agent tried, all half turns stay different in G′.  Section 12 tells what happens when rays *must* be different.

8. What it proves
-----------------

An agent worked on the open questions.  The three theorems hold, but nothing follows about systems with few bases or at most 30 rays that we could not prove before.

| question | answer (by the agent) |
|---|---|
| can the rules of the group force h_v = 1 or h_v = h_w, and so exclude a graph? | not in any of 2213 unembeddable graphs tried; in a ring of four the group does not see that two rays must coincide |
| does counting modulo 2 give a lower bound? | hardly: at least 5 bases, added ones included |
| do larger finite groups help, such as the rotations of a cube or an icosahedron? | no: their half turns can be coloured with three colours, so a map to them exists only if a three-colouring does |
| is it known? | such groups are studied for quantum games, as *solution groups* (Cleve, Liu and Slofstra); this use for graphs in three dimensions was not found |

For the cube (9 half turns) and the icosahedron (15) we checked the three colours ourselves.

9. A looser world, and what uses three dimensions
-------------------------------------------------

One thing did come out.  Give every ray *two of six* colours, with no colour in common at a right angle, and let c be half the number of common colours.
Then a base uses all six colours, and the rule for a base and the rule for a right angle hold.  But this is not space: in a ring of five the other pairs can add up to 2.5.

![A ring of five where every ray has two of the colours 1 to 6; the five other pairs share one colour each](../writeup/img/looser-world.svg)

So the first two rules of round 39 hold in this looser world and cannot exclude a graph that lives there.  Two of our linear rules do use that space has three dimensions:

| rule | in space at most | in the looser world |
|---|---|---|
| [rings of five](39-rings-of-five.md) | 2 | 2.5 |
| [three squares round a base](28-three-forced-ones.md) | 1 | 1.5 |

For three squares take a = 12, b = 34, c = 56, and u = 35, v = 15, w = 13: each two of u, v, w share one colour.

The graph with 12 rays of round 39 lives in the looser world too: weights on its 8 colourings give every ray the colour 1 exactly a third of the time.  Only a rule for three dimensions can exclude it.

**Next.**  Look for more linear rules of this kind: true for every three-colouring and in space, false in the looser world.

10. The whole group at once
---------------------------

Can the group give a bound when all of it is used together?  We tried two objects; an agent worked them out.  The answer is no, with a reason.

**All sign choices form a code.**  Write down for each base which of its four sign patterns a sign choice gives, with 0 for the bad one +, +, +.  The words form an additive code over four letters, and

> a graph has no colouring exactly when every word of its code has a 0.

But the code knows only the graph.  There are graphs without a ring of four and without a colouring on 20 rays with 10 bases.  So no argument from the code and the ban on rings of four alone gets past those numbers, while at least 11 bases are proved with geometry.

**One formula, 1 in space and 0 for signs.**  For a base take e = (1 + h_a + h_b + h_c)/4.  In space e = 0; for signs e = 1 if the base is bad and 0 if not.  Multiply 1 − e over all bases: in space the result is 1, and for a system it is 0 under every sign choice.
It looks as if this ties space to colourings, but it does not:

> **Theorem 5.**  For a system, space and the signs are independent: for any 3 × 3 matrix and any 2^d numbers there is a combination of group elements with that matrix in space and those numbers under the sign choices.

*Proof.*  The map to space is irreducible, also over the complex numbers, because its image is dense (theorem 4).  The sign choices are different maps of dimension 1.  Irreducible maps that differ from each other are independent in this way (Burnside, Frobenius and Schur).  ∎

So a formula with "1 in space, 0 for signs" exists for every such group, and sets with a colouring can have one too.  For 13 rays with coordinates 0, 1 and −1, which have a colouring, a program found all 9 + 512 numbers free.

| route | how far |
|---|---|
| signs only | 10 bases or 20 rays |
| space only, not asking that rays differ | excludes no graph with a three-colouring |
| both, in a linear formula | independent |
| choose a point of the sphere and *round*: the nearest ray gets 1 | ties the two together; the source of [the cap rule](36-the-cap-rule.md) and of [taking over](35-taking-over.md) |

The last one is not linear, and that is why it can work.  So the global object to use is the sphere with all its points, not the group.

11. Folded and real placements
------------------------------

A three-colouring puts all rays on three lines.  Can one turn from there to a placement with all rays different?

**Turning a piece.**  Take two colours and a connected piece of the rays with those colours.  Turn the piece about the third line, by any angle: all right angles stay.
A right angle inside the piece turns as a whole, and a neighbour outside has the third colour, so it lies on the axis.  A turn by 90 degrees is a Kempe swap.  These turns are all the small motions there are, one for each piece (checked on 250 graphs, and by an agent on 13,444 colourings).

**What stops it.**  Turns about different axes disturb each other.  Follow a ring in two colours while unfolding: the third coordinates of its rays draw a path with horizontal and vertical steps, and this path must enclose area zero (by an agent).
For a ring of four the path is a rectangle, so one side is zero: two rays coincide.  That is our oldest rule.

**It works one way only.**  If a graph unfolds, one has a placement.  If not, nothing follows:

![Twelve rays in space, and the same graph folded onto three lines; three pairs of rays coincide when folded and are 35 degrees apart in space](../writeup/img/folded-real.svg)

These are the 13 rays of Yu and Oh without (−1, 1, 1).  In space nothing can move.  The graph has two three-colourings, and folded in either way nothing can move.  In both, the same three pairs of rays coincide, while in space they are 35.26 degrees apart.  So the two kinds of placement are not connected.

**For a system it does not even start.**  Leave out one right angle of a graph without a colouring: there is still no three-colouring.
A three-colouring has three colourings with 0 and 1 in it, one for each colour, and each must go wrong somewhere.  One wrong right angle spoils at most two colours: one occurs twice, another may be missing.  So at least two right angles go wrong.

This gives a small averaging rule.  Take three random perpendicular axes and give each ray the colour of the nearest one.  A right angle goes wrong with chance 0.0502 (numerical), and at least two do, so **a system has at least 40 right angles**.  Conway-Kochen has 71; our other rules are stronger.

12. When rays must be different
-------------------------------

Add to the law of one axis that different rays stay different, and the rule for a ring of four.  Then plain algebra, without angles or colourings, does exclude graphs (by an agent):

| graphs | excluded |
|---|---|
| 11 bases on 29 rays | 83 of 232 |
| candidates on 25 rays | 21 of 31 |
| candidates on 28 rays, a sample | 36 of 150 |
| 50 real systems, Conway-Kochen, Peres | 0 |

That is weaker than our other tests, and the proofs are long.  One small theorem came out.

![Three bases with two right angles between them; two triples that cannot both lie in a plane](../writeup/img/three-bases.svg)

> **Theorem 6.**  Let A, B, C be three bases with nine different rays, a0 at a right angle to c0 and a1 at a right angle to b0.
> Then a2, b1, c1 in one plane and a2, b2, c2 in one plane is impossible.

*Proof.*  Take a0, a1, a2 as the axes x, y, z.  As b0 is perpendicular to y and c0 to x, there are angles s, t, u, v with

 * b0 = (cos s, 0, sin s),  b1 = (−cos u sin s, sin u, cos u cos s),  b2 = (sin u sin s, cos u, −sin u cos s);
 * c0 = (0, cos t, sin t),  c1 = (sin v, −cos v sin t, cos v cos t),  c2 = (cos v, sin v sin t, −sin v cos t).

Two rays lie in a plane with z when their first two coordinates are proportional.  For b1, c1 and for b2, c2 this says

    cos u cos v sin s sin t = sin u sin v      and      sin u sin v sin s sin t = cos u cos v.

Put X = sin u cos u sin v cos v and multiply: X sin²s sin²t = X.  Either sin s and sin t are 1 or −1, and then b0 = a2 = c0.
Or X = 0, so one of the four factors is 0; then sin u sin v = 0 and cos u cos v = 0 by the two equations, and so sin u = 0 or cos u = 0.  Then b2 or b1 is the ray y, which is a1.  In each case two of the nine rays coincide.  ∎

With the two perpendiculars of the planes this is a graph on 11 rays (``J@`ICC[Gv_?``) from our library, so it was known to be impossible; now there is a proof by hand.
It has colourings with three colours, so no test with squared cosines alone can see it.  It is part of 53 of the 232 graphs with 11 bases (by the agent).

Checked with a small program: the numbers in section 5, all sign choices of Conway-Kochen and Peres (Peres: 448 with one bad base, none with 0), the matrix identities on random rays, the examples of section 9, and the twelve rays and the chance of section 11.  The numbers of section 7 come from the same program and from GAP.  The proofs of theorems 1 to 3 are by hand, and an agent went through them; nobody else has read those of theorems 4 and 5 yet.
