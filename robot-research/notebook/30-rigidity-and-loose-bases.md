Thirtieth round (29 December): rigidity, fields and eleven bases
================================================================

[index](../IDEAS.md) | [previous](29-chains-and-switches.md) | [next](31-hand-proofs-in-lean.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Three questions: must a small system be rigid, what does the field of its
coordinates say, and can 11 bases on 29 rays be excluded through the loose
bases of [round 29](29-chains-and-switches.md)?  The same thing happens each
time: the graph alone allows it, so a proof has to use space, and it needs the
price of a ray that is forced to 0 or 1.  Nothing here raises the bound.
Raw work: `~/ks-results/agents/rigid`, `field`, `chains/E3` and `chains/E4`.

| question | answer |
|----------|--------|
| are the graphs of the search rigid? | all candidates and all known systems, by count; the bare structures are far from it |
| does the graph show whether a set is rigid? | "flexible" for certain; "rigid" only usually |
| is a system on at most 30 rays rigid by count? | open; false for graphs; two large blocks are impossible, other cases closed if search results hold |
| does the field of the coordinates give a bound? | no; but every system has a second position or obeys arithmetic at 2 |
| can 11 bases on 29 rays be excluded? | one structure of 18 is; four more, and one on 30 rays, only under a condition |
| does the graph alone exclude them? | no: 15 graphs with three loose bases, none of them embeddable |

1. Counting freedoms
--------------------

A ray has two freedoms, a right angle takes away at most one, and turning the
whole set accounts for three.  So n rays need at least 2n - 3 right angles to be
rigid, and no part may waste them.  The pebble game finds the freedoms that
are left (`experiments/rigidity/count.cpp`).

![Right angles beyond what a rigid set needs: bare structures -20 to -11, candidates of order 28 +3 to +9, known systems +9 and more](../writeup/img/freedoms.svg)

 * The search starts from structures with bases only.  On 28 rays they have
   20, 17, 14 and 11 freedoms for 11, 12, 13 and 14 bases.  With fewer bases
   there is further to go.
 * All candidates of orders 25 to 28 are rigid by count, with 3 to 9 right angles
   to spare.  Leaving out one right angle, in 400 of them, makes something loose
   in 6 of 23,612 cases.
 * All 21,153 known systems are rigid by count, with at least 9 to spare.

**What the count proves.**  If it says flexible, the set is flexible, at least
to first order, in every position.  If it says rigid, the set can still move,
because some right angles follow from others.  In 1,000 random parts of four
systems the count said flexible 915 times, always rightly, and rigid 85
times, 7 times wrongly.

2. Is a small system rigid?
---------------------------

![The system on 36 rays: a rigid block of 30 rays and two loose bases with 12 freedoms and 11 right angles](../writeup/img/loose-piece.svg)

The smallest known system that moves has 36 rays
([round 17](17-motions-and-left-field.md)).  Its loose piece shows the price: it
stops only colourings in which all rays it hangs on are 1.

**The graph alone does not do it.**  There is a graph on 25 vertices, 3-connected,
without a ring of four, that has no colouring, needs every vertex and is
flexible (checked, `experiments/rigidity/flexible-graphs.g6`).  It is a block of
19 vertices with the same loose piece.

**Cases up to 30 rays**, by an agent.  A rigid part is a base or has at
least 12 rays, so there are at most two large blocks.

| what could move | status |
|-----------------|--------|
| two large blocks, all forms | closed (second attempt, see below) |
| one block and 6 to 11 further rays | closed if a ray that is always 1 needs 23 rays, and two need 25 |
| one block and 12 to 15 further rays | closed; for blocks of 17 and 18 rays only if a ray that is always 0 needs 20, which is now known ([round 32](32-forcing-a-zero.md)) |
| one block and 16 to 18 further rays | open |
| no large block, 29 or 30 rays | open |

*The simplest form with two blocks.*  Each block has at most 15 rays, among them
u and v that are never both 0.  Then the ray perpendicular to u and v is always 0,
in a set of at most 16 rays.  Our searches found none below 20.

*All forms with two blocks*, later the same day, without that search result:

> **Theorem** (computer).  In a set of at most 16 rays that is rigid by count,
> other than a base, no ray is always 0, none is always 1, and no two are never both 0.

There are 759,132 graphs to look at, on 12 to 16 vertices; 2,611 of them do force
something, all on at least 14, and none of these is embeddable.  A second program
found the same 2,611 graphs, and a numerical search no position for any of them.  The exact
proofs are the agent's: 1,018 contain a graph of our library, 773 were
refuted by z3, and 820 contain one of those.  With this theorem every
arrangement of two blocks and up to five bases between them has a colouring; that
case analysis was not repeated.

The numbers 25, 23 and 20 are results of searches, not proofs
([round 26](26-what-a-base-does.md)).  With one block and two loose bases the piece of the
picture is the only possible one; that is why all known systems that move, up to
37 rays, look alike.

3. The field of the coordinates
-------------------------------

Rigid does not mean that there is only one position.  Peres is rigid and
has two: change the sign of the square root of 2.  All right angles stay, other
angles do not.  The result is the same set of 33 rays, with 24 of them exchanged,
so his graph has a symmetry that is no rotation or reflection of the set.

![Peres before and after changing the sign of the square root of 2: two rays at 9.7 degrees are then at 80.3 degrees](../writeup/img/two-positions.svg)

**Theorem** (by an agent; the outline was read, not every step).  Every
system has a second real position with the same graph and other angles, or
its coordinates obey an odd-even arithmetic at a place above 2, as the rational
ones do.  It uses the result on odd primes of [round 19](19-ten-ideas-worked-out.md) and
Hilbert reciprocity.  Now in Lean, with Hilbert reciprocity as a hypothesis
([round 31](31-hand-proofs-in-lean.md)).  Conway-Kochen is of the second kind, Peres of the first.

**Using the freedom of a system that moves.**  One can often choose the free
number so that all coordinates become rational.  That gives no
contradiction: a system cannot be coloured by residues in any position.  The
system on 36 rays shows it.  In one position all its rays have whole coordinates, among
them (4, -13, 5) and (5, 10, 22), with the same 79 right angles, no colouring and
every ray needed (exact, `experiments/rigidity/moving36-whole.txt`).

At least 19,316 of the 21,153 known systems are rational after a rotation
(numerical, by the agent; 777 undecided).  Up to 35 rays Peres is the only exception among 60.

4. Eleven bases: many loose ones
--------------------------------

There are 18 structures with 11 bases on 29 rays and 7 on 30.  An agent went
through those with more than three loose bases.

> **Lemma.**  Let p lie in no gap of a loose base, and make the loose rays less
> than 45 degrees from p equal to 1.  Then the other bases have no
> colouring that avoids the neighbours of these rays.

Otherwise the two together would colour the system.  Six gaps cover at most 73% of
the sphere, so the loose rays must stop the rest for at least 27% of all directions.

![Three circles of 45 degrees round u, v and w have at most 2.05% of the sphere in common; 27.2% must be stopped and at most 22.3% can be](../writeup/img/three-caps.svg)

**Theorem.**  No system consists of bases through one ray and at most six
loose bases.  So 11 bases on 29 rays with one ray in five of them is impossible.
To stop the bases through z one needs three loose rays, perpendicular to the
three rays of one base.  Their circles have at most 2.05% of the sphere in
common, and there are too few such triples: 22.3% at most.  (Read step by step;
the two areas are numerical, the first computed twice.  Later the same day
proved in Lean without them: [round 31](31-hand-proofs-in-lean.md).)

| structures | |
|---|---|
| one ray in five bases, six loose | **excluded** |
| 29 rays: two rays in three bases each; a ray in four bases and a bow-tie; a path of three bases or a ray in three, with two bow-ties.  30 rays: three bow-ties | excluded if no right angle joins different trees of bases |
| the other 18 | open |

The condition is not harmless: in the old candidates 6 to 12 right angles join these
trees.  With them the best case gives 57.7% where less than 51.5% is needed.

5. Eleven bases: exactly three loose ones
-----------------------------------------

Then the other eight bases form four *bow-ties*: pairs of bases with one common ray.

 * **At most three right angles between two bow-ties** (checked by hand).  In
   each plane measure angles from the line that both planes share.  Two rays are
   perpendicular if the product of their tangents is -k, with k = 1/cos of the
   angle between the planes, so k > 1.  Four right angles force k^4 = 1.
   The rule holds in the candidates as well, so it separates nothing.
 * **The graph allows it.**  There are graphs of exactly this structure without a
   colouring and without a ring of four.  The agent kept 15; none is embeddable, by the
   rule of three squares, with certificates in whole numbers
   (`experiments/rigidity/eleven-29.jsonl`).
 * **Many right angles are needed.**  Outside the bases these graphs have 28 to 33.
   In general position 22 fit, and the most we ever fitted is 30.  But only 14
   is proved to be needed.

6. What to follow up
--------------------

 1. The four bow-ties alone: 20 rays.  Which right angles fit between them, and can
    three loose bases stop every colouring that is left?  Started.
 2. The open cases of section 2: one block with 16 to 18 further rays, and no block.
 3. A proof of a price: how many rays force a ray to 0?  Loose bases, rays forced to 1
    and rigidity all wait for it.  Started.
