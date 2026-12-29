Twenty-sixth round (28 December): what does a base do?
======================================================

[index](../IDEAS.md) | [previous](25-minimality-and-the-sphere.md) | [next](27-loose-bases-and-angles.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

The question behind this round: take one piece of a smallest system and ask
what it does.  If leaving it out changes nothing, it was not there.  So the
rest must be made such that exactly this piece is needed, and that has a
price in rays.  Twelve agents worked on it and on the open ends of round 25.
Nothing here changes a bound, and nothing is used in the run of order 28.
Raw work: `~/ks-results/agents/five28`; sets and checks in
`experiments/forced-rays/` and `experiments/few-bases/`.

| question | answer |
|----------|--------|
| a base with only three right angles to the outside, one per ray? | needs at least 29 rays in total; not excluded for 29 and 30 |
| how few rays force a ray to be 1? | 25 known, at least 23 |
| how many bases does a system really need? | at least 10; Peres needs only 13 of its 16 |
| the smallest system with every ray in at most two bases? | 55 rays known (was 66) |
| the proved table for 11 bases of round 25? | second check: no error found |
| something faster for 12 to 14 bases? | no |

1. A base that hangs on three rays
----------------------------------

Let a base a, b, c share no ray with another base, and let each of its rays
have one neighbour outside: w1, w2, w3.  Give a the 1 and b, c the 0: that
is allowed as soon as w1 is 0.  So the base does something only if **every
good colouring of the rest makes w1, w2 and w3 all 1**.  (Proved by hand.)

Sets that force rays to be 1, by random shrinking in whole vectors:

| forced in every colouring | smallest found | at least |
|---------------------------|----------------|----------|
| one ray 0 | 20 ([round 21](21-the-covering-conjecture.md)); 22 in whole vectors | 20, partly numerical (since [round 32](32-forcing-a-zero.md) exact) |
| one ray 1 | 25 | 23 |
| two, three or even five rays 1 | 29 | 25 |
| three rays 1 on which a new base fits | 30 | 25 |

![Thirty rays with one good colouring; a base on three of the nine rays that are always 1 cannot be coloured](../writeup/img/forced-thirty.svg)

`experiments/forced-rays/check.py` colours these sets in all ways, in whole
numbers.  In the set of 30 the base consists of three *new* rays with only
these three right angles to the set; together they are 33 rays without a
colouring.  A complete enumeration by an agent finds the same sizes in whole
vectors with entries up to 3.  Other coordinates are open: the set of 20 has
none in whole numbers.  We did not find such unconditional sets in the
literature; Cabello, Portillo, Solis and Svozil (arXiv:1805.00796) treat
sets that force a value *given* another one, and Uijlen and Westerbaan show
that a ray that is always 1 needs at least 17.

The lower bounds are our own searches, not proofs by hand.  With 25 + 3 = 28
such a base needs a system on at least 28 rays, and on at least 29 now that
order 28 has ended without a system.  To exclude it for 30 rays one needs 28 instead of
25.  A direct search is estimated at some hundreds of CPU-hours for 29 rays
and 5,000 to 10,000 for 30: not worth it.  The graph alone can never do it,
because three candidates of order 28 contain such a base.

**Backwards.**  A ray is always 1 exactly if it lies in a base whose two
other rays are never 1, and no base through it has another shape.  The first
ray that is never 1 costs nearly everything (20 to 22 rays); further ones
are cheap, because they share.  But sharing puts the forced rays close
together, and then no base fits on them.

2. When a base fits
-------------------

> For rays w1, w2, w3, no two orthogonal, there is a base a, b, c with a
> perpendicular to w1, b to w2 and c to w3 exactly if
> x^2 + y^2 + z^2 + 2xyz <= 1, where x, y, z are the inner products of the
> unit vectors.  If signs can be chosen so that all three angles are acute:
> exactly if **these angles add up to at least 180 degrees**.  If not,
> always.

![Three rays at equal angles of 45, 67 and 85 degrees: no base fits, a base fits, a base fits but no direction is near all three](../writeup/img/base-fits.svg)

Proved by hand; tested on 20,000 random triples against a direct search for
the base (`experiments/forced-rays/fit.py`), no exception.

There is a pull the other way.  Colour 1 all rays within 45 degrees of a
direction.  If that is a good colouring, the direction is within 45 degrees
of all three w.  If no such direction exists, the gaps of the other bases
cover the whole sphere, which takes 13 bases as far as we know and 10 for
certain.  So with fewer bases the w lie in a circle of radius 45 degrees:
for equal angles between 60 and 75.5 degrees.  About 17% of all triples pass
both tests (numerical).  No better lower bound came out of it yet.

3. The bases that are needed
----------------------------

![Peres with its 13 needed bases and the three that are not](../writeup/img/peres-needed.svg)

Ask for a 1 only in some of the bases.  Peres stays uncolourable when three
of its 16 are let go, in exactly one way, and then all 33 rays are still
needed (exact).  Conway-Kochen needs all 17.  The 13 of Peres are the same
13 whose gaps cover the sphere in [bases.md](../writeup/bases.md)
(numerical).

 * At least 10 bases are needed in this sense: the proof for ten bases
   carries over (read, not compiled again in Lean).  The proof for eleven
   does not yet: three structures are open.
 * If 12 bases cannot cover the sphere, 13 is the exact minimum.
 * No argument of the form "this colouring fails at a base" can show more
   than 13 bases.
 * For a search it is no help: the same structures with one condition fewer.

4. Every ray in at most two bases
---------------------------------

![Smallest known systems: 72, 66 and now 55 rays; 42 if only needed bases count](../writeup/img/two-bases-record.svg)

| system | rays | bases | pairs |
|--------|------|-------|-------|
| `flat55.txt` | 55 | 24 | 136 |
| `flat57.txt` | 57 | 23 | 136 |
| `weak42.txt`, at most two *needed* bases per ray | 42 | 23, of which 19 demand a 1 | 104 |

All coordinates are whole numbers, up to a factor sqrt 2 on one axis for the
55 and 57; `experiments/few-bases/check-exact.py` checks them exactly: no
colouring, and every ray is needed.  The 66 and 67 of round 25 belong to the
same family.  They were found by local search in one family, so 55 is no
lower bound.  Up to 30 rays the question of
[round 15](15-flat-systems.md) stays open.

5. The table for 11 bases, checked
----------------------------------

The rule of [round 25, section 2](25-minimality-and-the-sphere.md) was
derived again from nothing by an agent that had not seen the first
derivation.  No flaw.  Of the 84 numbers in the table, 33 were confirmed by a
certificate of its own; for the others its bound is up to 3.4% higher, or
there is none.  Attacks on 26 entries found nothing above the table.
`greedy-table-safe.json` takes the larger value each time.  Before order 29:
use that table, and add a guard for rays in no base.

6. The game with four colours
-----------------------------

Round 25 asked whether few bases always leave some box empty for some
position of the frame.

 * Up to four bases: yes (by hand).
 * Eleven bases: **no**.  There are eleven bases that keep all four boxes
   filled in every frame.  A certificate by an agent, and a separate search
   over 600,000 frames found no empty box; the margin is small.
 * So boxes alone cannot show more than "at least 11 bases".

Played as a game on the graph, candidates behave like real systems, and only
2 of 120 positions reached in free play can come from a frame.  No test
came out.

7. What did not work
--------------------

 * **Ten bases and half a gap.**  Still no proof.  For the base of section 1
   it would be enough that ten bases leave more than 3.03%; the best
   arrangement known leaves 8%.
 * **A separate search for a ray with one neighbour outside its base.**  The
   rest must then have no colouring with three given 0s.  Half of the
   problems were unfinished after ten seconds, where one and a half was the
   limit.
 * **An upper bound on the number of right angles.**  Between 11 bases on 30
   rays 33 further pairs fit, and only 27 are needed.
 * **Core first, loose bases last.**  No gain.
 * **A ring of five bases and six loose ones** is the slowest structure of
   order 28, at least 118 CPU-hours.  As a graph it can be uncolourable, so
   a proof needs geometry.  Without right angles between the loose bases it
   takes at least seven of them (exact).  A colouring rule fails 0.87 times
   on average on the worst arrangement found; below 1 means colourable.  Not
   a proof.
 * **A rule for 12 to 14 bases that acts early.**  None.  In passing: the way
   the run divides its slow structures costs about twice the time of not
   dividing them.  Dividing where the solver itself decides first costs
   nothing on four cases.

8. What to follow up
--------------------

 1. Prove that ten bases leave more than 3.03% of the sphere uncovered.
    That excludes the base of section 1 in systems with 11 bases.
 2. A better bound than 25 for three forced rays on which a base fits.
 3. Divide slow structures at the solver's own first decisions; test on a few
    large ones before order 29.
 4. Smaller systems with every ray in two bases, in other families.
