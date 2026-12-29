Twenty-eighth round (29 December): three forced 1s, and a rule for every base
============================================================================

[index](../IDEAS.md) | [previous](27-loose-bases-and-angles.md) | [next](29-chains-and-switches.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

A loose base shares no ray with another base.  Suppose each of its three rays
has only one neighbour outside it.  Can that happen in a smallest system?  We
reasoned backwards, one step at a time.  The question is still open, but on
the way we found a short rule that holds for every base and excludes every
candidate we tried.
Raw work: `~/ks-results/agents/five28` (`main/deg1`, `main/three1`, `AB`),
`~/ks-results/agents/punch`, `three-rule` and `two-pairs`.

| question | answer |
|----------|--------|
| what must the rest of the system do? | force three rays to be 1 in every colouring |
| in how many ways? | four, by how the bases of those rays share their 0s |
| is one of the four excluded? | not by a proof; up to 28 rays only by the search |
| what holds in all four? | the squared cosines between the three 1s add up to at most 1 |
| what does that give? | a test in whole numbers: all 1622 candidates of orders 25 to 27 |
| does it make the search shorter? | no, measured |
| does "every colouring is balanced" lead anywhere? | to loose bases: one hangs on every balanced colouring |
| do the prices of the pieces add up? | no: two impossible pairs cost little more than one |
| must a small system contain the 13 rays of Yu and Oh? | no proof; every known one up to 35 rays does |

1. Backwards from the loose base
--------------------------------

Call the three outside neighbours u, v and w.  If one of them is 0 in some
colouring of the rest, the base can be coloured too.  So all three are 1 in
**every** colouring of the rest.

**One fixed 1.**  A ray is always 1 exactly if it lies in a base whose other
two rays are never 1 ([round 26](26-what-a-base-does.md)).

**Three fixed 1s.**  So there are three such bases.  Two of them share at most
one ray, and that leaves four cases (by hand).

![Four cases: the three bases share one 0, share two, share one between two of them, or share nothing](../writeup/img/four-cases.svg)

| case | where the 1s can be, if the loose base is to fit | graphs up to 28 rays | at 29, part of the search |
|------|------|-----|-----|
| A | in one plane, neighbours at most 90 degrees apart | 0 | 0 |
| B | right angle at the middle one, the outer two at least 70.5 degrees apart | 92 | 143 |
| C | only the condition of section 2 | 166 | 342 |
| D | only the condition of section 2 | 38 | 34 |

These are candidates: graphs without a colouring, none of them embeddable.
Case A does exist: a known system on 46 rays has such a base (recomputed).

**One fixed 0.**  If a ray p were 1, take a base without p.  Either one of its
rays is perpendicular to p, and one of the other two is within 45 degrees of
p; or none is, and one is within 54.7 degrees.  Every such pair must lead to a
contradiction, and close pairs are expensive: up to 16 rays the smallest angle
found is 36.87 degrees, on 15 rays (numerical).

**All together.**  The three bases do each other's splitting.  Case B needs at
least six impossible pairs, one of them at most 35.3 degrees apart.  Such a
pair needs at least 17 rays (numerical), a single fixed 0 at least 20.  What is
missing is how many rays the pairs can share.

2. Three squares round a base
-----------------------------

> Let a, b, c be a base, u perpendicular to a, v to b and w to c.  Then
> (u.v)^2 + (u.w)^2 + (v.w)^2 <= 1.

![A base with the three circles perpendicular to its rays, and one ray on each; the squared cosines between them add up to 0.75](../writeup/img/three-squares.svg)

**Proof.**  With a, b, c as axes, u = (0, u2, u3), v = (v1, 0, v3) and
w = (w1, w2, 0).  Put s = u3^2, t = v3^2 and r = w1^2.  The sum is
st + (1 - s)(1 - r) + (1 - t)r.  It is linear in each of s, t and r, all
between 0 and 1, so it is largest at a corner, and there it is 0 or 1.

For the loose base this says that the three fixed 1s cannot all be close
together, in each of the four cases.  But the rule holds for *every* base.

**As a test.**  Take the squared cosines of a graph as unknowns.  For every
base and every other ray they add up to 1
([embeddability](../writeup/embeddability.md#2-a-linear-program-in-squared-cosines)).
Add the new rule for every base and all u, v, w.  If that has no solution, the
graph is not embeddable.

| graphs | excluded |
|--------|----------|
| candidates of orders 25, 26 and 27 | 1622 of 1622 |
| candidates of order 28, a sample | 200 of 200 |
| with the loose base above, orders 25 to 28, **without that base** | 296 of 296 |
| the same, order 29, part of the search | 517 of 519, two more with the products of sines |
| known systems, as a check | 0 of 240 |

Every exclusion is a sum in whole numbers.  Those of the first, third and
fourth row are in `experiments/three-squares/`; `check-cert.py` checks them and
shares no code with the program that made them.

The test needs no colouring and none of the angles of
[round 27](27-loose-bases-and-angles.md).  We did not find the rule in the
papers we read.

3. What it does not do
----------------------

 * It tests a given graph.  It does not say how many rays are needed.
 * It does not help inside the search.  An agent tested 3600 half-finished
   graphs from structures with 11 to 14 bases, 750 of them with 11: the rule
   excludes 24, none with 11 bases, and never before 10 right angles were
   added.  The solver drops 23 of the 24 at once by itself.
 * No rule about space alone can exclude the 67 slow structures of
   [order 28](24-the-run-of-order-28.md) from their bases: all 67 exist as
   rays (numerical, by the agent).  A rule that helps there must use
   colourings as well.
 * A separate search for this loose base saves nothing: the search for order 29
   meets the same graphs.  We stopped it after a ninth of its first part.

4. Balanced colourings and loose bases
--------------------------------------

A colouring is *balanced* if weights on its 1s make the sum of w v v^T the
identity ([round 22](22-colouring-rules.md)).  If every set on at most 30 rays
has a colouring that is not balanced, the minimum is 31.  An agent tried again,
with the case trees and angles of round 27.  **No proof, and no counterexample
up to 30 rays.**  But there is a link with section 1:

> On every balanced colouring a base can be hung that stops it.

**Proof.**  Take the 1s with positive weight and the matrix of their inner
products, scaled by the weights.  It is a projection of rank 3.  If the
product of the three inner products were positive for every triple, signs could
be chosen that make all entries positive, and the largest eigenvalue would be
simple (Perron), not threefold.  So some triple has a negative product.  Then
the condition for a base with one ray perpendicular to each of the three is
always met ([round 26](26-what-a-base-does.md)).  In that colouring the new
base has three 0s.

So a set whose colourings are all balanced becomes a system by hanging at most
one base per colouring.  The 33 rays of round 22 have 12 balanced colourings,
and three bases stop them all: **a system on 42 rays with seven loose bases**,
fewer rays than the 43 known for six.  It is in
`experiments/loose-bases/seven-loose-42.txt`, to 55 digits; `check.py` finds no
colouring, and every ray is needed.

![Smallest known systems with 0 to 7 loose bases: 31, 33, 34, 36, 37, 39, 43 and 42 rays](../writeup/img/loose-sizes.svg)

5. The 13 rays of Yu and Oh, and a stretched cube
-------------------------------------------------

If a smallest system had to contain the 13, a search of 400 to 900 CPU-hours
would settle 30 rays ([round 20](20-checked-searches.md)).

| known systems | with the 13 | without |
|---------------|-------------|---------|
| 31 to 35 rays | 60 | 0 |
| 36 rays | 119 | 1 |
| 37 rays | 372 | 1 |

Nearly all known systems belong to a few families around the cube, so this may
say more about them than about small systems.  The agent found a system on 39
rays with at most five of the 13.  There is a list of pieces of which every
system contains one, except for one open case, and that case is as hard as the
bound itself.

**What two diagonals fix.**  Leave out two of the four space diagonals.  The
other eleven rays, as a graph, can be placed in space in one way only: as a
cube stretched along an axis, by any factor (by hand).  With three diagonals
only the cube itself is left.

![Eleven rays of a cube, and the same graph with the cube stretched by 1.8](../writeup/img/stretched-cube.svg)

A search for systems that contain a stretched cube would look in the likeliest
place, but would give no bound.

6. What two impossible pairs cost together
------------------------------------------

An impossible pair is two rays that cannot both be 1.  We knew what one costs:
11 rays at 63.4 degrees, 15 at 36.9.  A bound by adding such prices needs that
two pairs share little.  They share nearly everything.

![At 63.4, 45, 36.9 and 35.3 degrees: one pair 11, 15, 15 and 17 rays; two tied pairs together 17, 19, 23 and 24; without sharing 23, 31, 31 and 35](../writeup/img/two-pairs.svg)

 * The four sets are in `experiments/two-pairs/`; `check.py` confirms them.
 * Of the 136 smallest graphs on 15 rays for one pair, 131 contain a second
   pair already (by the agent).
 * No set on 16 rays or fewer has the tie of case B at any angle (numerical;
   exact certificates for 34 of the 146 graphs).
 * Two pairs of case B at 35.3 degrees fit on 24 rays, and we would have to
   exclude 26 and 27.  **So this part of case B cannot exclude it alone.**

A proof that adds the prices of pieces is closed.

7. What to follow up
--------------------

 1. Why do three fixed 1s on few rays end up too close together?  With 30 rays
    there is a set where a loose base fits, so a proof must use the number of
    rays.
 2. The new rule in Lean.  The proof is short and the sums are in whole
    numbers.
