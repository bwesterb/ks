Thirty-sixth round (30 December): the cap rule
==============================================

[index](../IDEAS.md) | [previous](35-taking-over.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

The rules of rounds 33 and 35 give one inequality for the whole sphere.  This round
has one for *every ray*, and it is much stronger.  The bound stays 29, because it is not yet a
theorem about all graphs.  Raw work: `~/ks-results/agents/outside/JOINT` and `CAPALL`.

| question | answer |
|----------|--------|
| can a graph with 16 or 17 bases be excluded by such an argument? | yes: all 31 candidates on 25 rays, in Lean |
| what about other candidates? | 91% of those on 26 rays and 81% on 27 fall with two numbers |
| do real systems pass? | yes, with a quarter to spare |
| are all graphs with 11 bases excluded? | open; the hardest one found stays 5% below the line |
| and 12 bases? | the hardest one found stays 4% below, with only one ray below |

1. The rule
-----------

Take a ray v and only directions p within 45 degrees of it.  Then v always has the 1.  In a system some base still has no ray within 45 degrees of p.
These p are 1 - 1/√2 = 29.29% of all directions.

![Left: the circle of v on the sphere.  Right: in Conway-Kochen the regions where a base fails cover this circle](../writeup/img/cap-rule.svg)

Only two numbers from space are needed.

| a base fails, and in the circle of p is | share of the directions at most |
|---|---|
| one given neighbour of the base | k = 5.071% (exact, in Lean) |
| two given neighbours, at different rays of the base | h = k/2 = 2.536% (in Lean); numerically 2.24%, we use 2.26% |

> **Theorem (cap rule).**  Let v be a ray of a system.  Choose events of these two kinds with weights, such that for
> every set of rays without a right angle *that contains v* the weights of what happens add up to at least 1.
> Then the weights times the numbers add up to at least 29.29%.

*Proof.*  Let p be within 45 degrees of v, and take the rays within 45 degrees of p.  No two are at a right angle, and v is one of them.  So the
events that happen at p have weight at least 1.  Average over all directions.

So if the ways to fail are too few for a *single* ray v, the graph is impossible.

*Why h = k/2.*  Let u and w be the two neighbours.  Reflect the set of these directions in a plane through two rays of the base.  The copy does
not overlap the set, and in both u is in the circle.  So twice h fits in k.

An example, the 26th of the candidates on 25 rays.  Every set that contains a certain ray v makes one of seven events happen: one with a given neighbour,
six with two.  They add up to 5.07% + 6 · 2.26% = 18.6%, far less than 29.29%.

2. What it excludes
-------------------

![Bars per number of rays: excluded and passing](../writeup/img/cap-lists.svg)

Checked by listing all sets of rays for each graph.  With h = 2.26%, so numerical, except the 31 graphs on 25 rays: those are in Lean, with proved numbers.

 * 14 of these 31 cannot be excluded by the finest weights of the pattern rule ([round 35](35-taking-over.md)).
 * All graphs with 11 to 14 bases in these lists fall.
 * Conway-Kochen costs 36.7% and Peres 37.3%.  Of 40 graphs on 26 and 27 rays that pass half cost less than 30.5%, so they are close to the line.
   But one costs 41.8%, more than the real systems, so better numbers alone will not exclude every graph.

3. How hard can a graph be?
---------------------------

For a theorem the typical graph does not matter, only the hardest one.  So we searched on 29 rays: move
right angles, keep the graph without a colouring, and make its cheapest ray as dear as possible.

![A line from 14 to 40 per cent: graphs with 11, 12 and 13 bases left of 29.29, real systems right of it](../writeup/img/cap-scale.svg)

| bases | structures tried | graphs found for | hardest | rays below the line |
|---|---|---|---|---|
| 11 | all 18 | 15 | 27.7% | 5 |
| 12 | 15 of 348 | 12 | 28.2% | 1 |
| 13 | 15 of 9,388 | 13 | 25.4% | 7 |

In 397 graphs from our lists for three loose bases and four bow-ties the cheapest ray costs 14% to 23%, and mostly 9 to 15 of the 29 rays are below the line.

The searches were short, so this is no proof, and for 12 and 13 bases it says little.  The hardest graph with 11 bases has cost k + 10h; with the proved h that is 30.4%, too much.  So a sharper
proof for h is needed too.

> **Open.**  Does every graph without a colouring with 11 bases on 29 rays, without a ring of four, have a ray whose sets are paid by less than 29.29%?

The sharper form is open too: one event k and at most ten different events h, each paid once.  (For a while this page called that false; the graph in question does have such a ray, see [round 37](37-squeezing.md).)

This is a question about graphs only.

4. For the search
-----------------

Extra right angles never undo an exclusion, so the rule could stop a whole branch.  But it only works once v is always 0 without
its own bases, which needs at least 20 rays ([round 32](32-forcing-a-zero.md)).  That is late.  The gain has to come from a theorem.

5. How far can blame per base go?
---------------------------------

[Round 35](35-taking-over.md) hoped for 14 or 15 bases.  That was too much.  Peres needs only 13 of its 16 bases ([round 26](26-what-a-base-does.md)), and
arguments of this kind see only needed bases.  So they can exclude at most 12.

 * No sharper rule for a single base helps: in Peres one base fails at 9.2% of the directions and is the only one to fail there, more than the 9.09% that
   11 bases need on average.
 * The bases that fail together are mostly far apart: 63% of the overlap in Peres is between bases without a common ray or a right angle between them (by an agent).

A second direction next to p gives one more count: a system with 11 bases has at least 62 triples of a base, a ray of it and a neighbour
outside (by an agent, partly numerical).  For three loose bases and four bow-ties that is 23 extra right angles, less than the 29 we have.

6. In Lean
----------

`CapRule/` in [`lean-structure/`](../lean-structure/README.md): the rule for any graph and any weights, both numbers, the 31 graphs, and the take-over theorem of round 35
inside a circle.  Controls: Conway-Kochen satisfies the inequality at every ray, and without "that contains v" it is false.

7. Next
-------

 1. The open question above, by cases: why must some ray have so few ways to fail?
 2. A proof that h is at most 2.26%.  (Done by certified computation, [round 37](37-squeezing.md).)
 3. Take-over inside the circle of every ray, added up over the rays.

Programs: `cap-rule.py` and the hardest graphs `cap-hard.g6` in [`experiments/pattern-rule/`](../experiments/pattern-rule/README.md).
