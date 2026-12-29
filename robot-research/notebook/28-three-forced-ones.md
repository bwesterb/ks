Twenty-eighth round (29 December): three forced 1s, and a rule for every base
============================================================================

[index](../IDEAS.md) | [previous](27-loose-bases-and-angles.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

A loose base shares no ray with another base.  Suppose each of its three rays
has only one neighbour outside it.  Can that happen in a smallest system?  We
reasoned backwards, one step at a time.  The question is still open, but on
the way we found a short rule that holds for every base and excludes every
candidate we tried.
Raw work: `~/ks-results/agents/five28`, `main/deg1`, `main/three1`, `AB`.

| question | answer |
|----------|--------|
| what must the rest of the system do? | force three rays to be 1 in every colouring |
| in how many ways? | four, by how the bases of those rays share their 0s |
| is one of the four excluded? | not by a proof; up to 28 rays only by the search |
| what holds in all four? | the squared cosines between the three 1s add up to at most 1 |
| what does that give? | a test in whole numbers: all 1622 candidates of orders 25 to 27 |
| does it make the search shorter? | no |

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
 * It has not been tried inside the search.  The similar rule of round 27 made
   the search 13 to 20% slower, because it acts too late.
 * A separate search for this loose base saves nothing: the search for order 29
   meets the same graphs.  We stopped it after a ninth of its first part.

4. What to follow up
--------------------

 1. Why do three fixed 1s on few rays end up too close together?  With 30 rays
    there is a set where a loose base fits, so a proof must use the number of
    rays.
 2. The new rule in Lean.  The proof is short and the sums are in whole
    numbers.
