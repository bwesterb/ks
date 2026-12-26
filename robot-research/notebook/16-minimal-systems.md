Sixteenth round (25 December): what a smallest system looks like
================================================================

[index](../IDEAS.md) | [previous](15-flat-systems.md) | [next](17-motions-and-left-field.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Question from the user: which properties must a minimal system have,
because otherwise a ray could be left out?  An agent looked for them;
the main session checked what is marked as checked.  Raw work in
`~/ks-results/agents/minimal`, programs in `experiments/minimal/`.

*Smallest* means: no system has fewer rays.  This is stronger than "no
ray can be left out", and the proofs below need it.

What was known
--------------

The agent first reported these as new.  They are not:

| property of a smallest system | where |
|---|---|
| not 3-colourable, 4-colourable, degree at least 3, every ray in a base | Arends, master's thesis (Oxford, 2009), propositions 1, 3, 15, 16 |
| connected | Arends, Ouaknine and Wampler (2011) |
| no two edges disconnect it | Uijlen and Westerbaan, the paper in `../paper`, "edge-triconnected", with *types* |
| no two rays disconnect it, up to 30 rays | rounds [1](01-ideas-and-census.md), [3](03-paths.md), [5](05-more-left-field.md), with types; unreviewed program |

The *type* of some rays in a part of the system is the set of colourings
that part allows on them.  The paper bounds the size of a part from below
by its type (a computation), and two parts together then need more than 31
rays.  So those proofs use a computation and the system of Conway and
Kochen.

Second proof, by rotation
-------------------------

This one uses neither.  It needs only the collapse lemma of
[limits.md](../writeup/limits.md): if G is not colourable, any map of its
rays to rays that keeps orthogonal pairs orthogonal has a system as image.
So if part of a smallest system can be moved, keeping all orthogonal
pairs, until two rays coincide, we have a contradiction.

![Two parts that share one ray x: turn one part about x until two rays coincide](../writeup/img/rotate.svg)

**Proposition 1.** No single ray disconnects a smallest system.
*Proof.*  Let the parts A and B share only x, with no other pairs between
them.  Then x has a neighbour a in A and b in B, both orthogonal to x.
Turn B about x until b = a.  All pairs survive and two rays coincide.  ∎

**Proposition 2.** No two orthogonal pairs disconnect a smallest system.
*Proof.*  Let the rays be split into A and B with at most two pairs
across.  We look for a rotation g of B that keeps these pairs and makes a
ray of B coincide with one of A.

 * *No pair.*  Any g that makes two rays coincide.
 * *One pair a, b.*  A base has no or at least two of its pairs across, so
   the base of a lies in A.  Let c be another ray of it and take gb = c.
 * *Two pairs with a common ray, a, b1 and a, b2.*  As a has at least three
   neighbours, it has one, c, in A.  Take gb1 = c and turn on about c.
   The rays at the angle of b1 and b2 from c form a cone, which meets the
   plane orthogonal to a, as c lies in that plane.  Take gb2 there.
 * *Two pairs a1, b1 and a2, b2 without a common ray.*  No base crosses.
   Let s be the angle of a1 and a2, and t that of b1 and b2; by symmetry
   t >= s.  Let c, c' be the other rays of the base of a1, which lies in A.
   Then cos^2(c, a2) + cos^2(c', a2) = sin^2 s, so one of them, say c, has
   cos(c, a2) <= sin s / sqrt 2 < sin t.  Take gb1 = c, which is
   orthogonal to a1, and turn on about c.  The cone of angle t about c
   meets the plane orthogonal to a2 exactly if cos(c, a2) <= sin t.  Take
   gb2 there.  ∎

Both proofs were checked by hand by the main session, and the last case
also on 100,000 random configurations (`rotation-check.py`), without a
failure.  They hold for every size.  We found no such argument in the
literature, after a short search only.  Up to 30 rays they say nothing
that the types did not.  No use for pruning: they exclude only 57
candidates of order 27, all of which contain a smaller candidate.

Two remarks on the paper
------------------------

Neither affects a result.

 * The table of types has the non-trivial type {00, 10, 01} from 10
   vertices on.  It occurs on 8: `GwCyS_`, with rays (0,0,1), (0,1,0),
   (1,0,0), (1,-1,-1), (2,1,1), (0,1,-1), (1,0,-2), (1,1,0), of which the
   last two are never both 1.  This is the gadget of Arends, who found by
   enumeration that it is the unique smallest squarefree graph with this
   property (proposition 4 of the thesis).  The proofs in the paper do not
   use the entry.
 * In the proof of edge-triconnectedness, "cannot contain (0,0)" is taken
   to need 17 vertices, but the type {01, 10} has 16 in the table.  The
   totals become 33 and 32 instead of 34, still more than 31.

Which pairs are needed
----------------------

 * All 71 orthogonal pairs of Conway-Kochen are needed, and all 72 of
   Peres: without any one of them the graph is colourable.  Checked with
   separate code (`pairs-needed.py`).
 * In general "no ray can be left out" does not imply this: of 21,153 such
   real sets on at most 46 rays, 43 need all their pairs.

Moving a system until rays coincide
-----------------------------------

The same idea as a search (`flex3.py`): drop pairs that are not needed;
if the system can now move, move it until rays coincide; remove rays that
are not needed; repeat.

 * 1623 runs from real systems on at most 46 rays, 122 collapses.  Four
   runs ended in the system of Conway and Kochen, none below 31.
 * Of 84 sets that moved, 70 reached a coincidence and 14 did not in six
   attempts.
 * The search cannot start from Conway-Kochen, which is rigid (also
   Trandafir and Cabello, arXiv 2501.11640, over the complex numbers).
   They assume that the smallest system is rigid.  By the collapse lemma
   that would follow if every motion led to a coincidence.
 * Flat sets with few further pairs ([round 15](15-flat-systems.md)) have
   many free angles.  Showing that they can always be moved into a
   coincidence would exclude them as smallest systems.  Not tried.

Smaller things
--------------

 * A ray that can never be 1 needs at most 22 rays (`f0-22.txt`, whole
   coordinates up to 2, 11 bases).  Checked with separate code.  The lower
   bound is 19, unreviewed.
   Later: 20 rays are enough (38 pairs, 11 bases, coordinates in the field
   of sqrt(sqrt 2 - 1)); all 21 colourings give that ray 0, checked with
   separate code.  That 19 are not enough rests partly on numerics.
 * Reported by the agent, **not checked**: up to 33 rays, three pairs
   disconnect a smallest system only by cutting off one ray of degree 3,
   or one base whose rays all have degree 3 (and then n >= 28).  The proof
   continues the method of the paper, with the tables of
   `types/tables.txt`.
 * Statistics without an argument: of 60,554 real sets in which no ray can
   be left out, all but four have a base with two rays that each lie in at
   least three bases.  The smallest exception has 37 rays.
 * Nothing found forces a ray into three bases.  The bound stays at 28.

*Added 25 December:* a wider search did not find the proof by rotation
either; what was searched is in
[literature](../writeup/literature.md#what-was-searched).
