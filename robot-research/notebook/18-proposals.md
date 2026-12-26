Eighteenth round (25 December): thirty-five ideas
=================================================

[index](../IDEAS.md) | [previous](17-motions-and-left-field.md) | [next](19-ten-ideas-worked-out.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Ten agents, five Fable (F6 to F10) and five Opus (O6 to O10), were asked
only to *propose* work for others: with a first step, a control, a cost
and a chance of success.  They knew what had been tried.  Their 51
proposals are 35 different ideas.  The full texts, with first steps and
stop rules, are in `~/ks-results/agents/ideas2/`.

**Nothing on this page is a result.**  Chances and costs are the guesses
of the agents (agent hours; CPU-hours), and most supporting numbers come
from checks of a few seconds that nobody repeated.  "Chosen" ideas are
being worked out by ten new agents, in `~/ks-results/agents/round19/`.

![The 35 ideas, who proposed each, and which ten lines of work were started](../writeup/img/proposals.svg)

Trust in the bound of 28
------------------------

| # | idea | by | chance | cost | |
|---|------|----|--------|------|-|
| 1 | Check that the list of 425,593,323 structures of order 27 is complete, by counting pairs (structure, base) in two ways (Yu's identity) | O6 O7 O8 O9 O10 F8 F10 | 80 to 95% | 1 to 10 h; 5 to 100 | no: the user does not want this count |
| 2 | Plant uncolourable graphs that our programs did not make (from finite fields, from the archive of ZchengH20) and see whether the search finds them | O7 F6 F7 | 85 to 90%; 3 to 5% to find an error | 1 to 6 h; 10 to 60 | chosen |
| 3 | Public spot check: fix the programs, let a public random number choose a million structures, make a checked certificate for each | O7 | 70% | 3 h; 10 to 50 | |
| 4 | What can signs and order prove alone?  One candidate of order 27 passes the sign test, so not more than 27; try stricter rules, then a proof checked in Lean without a library | O9 F9 | 30 to 65% | 3 to 25 h; 5 to 10 | |
| 5 | Time the public program of ZchengH20 on parts of order 27: a full run would give 28 over C with other people's code | O9 | not given | with 1 | |
| 6 | Hide known systems and measure which of our searches finds them: what is "nothing on 28 to 30 rays" worth? | O9 F9 F10 | 75 to 85% | 5 to 8 h; 20 to 60 | chosen |

The rule of 23
--------------

| # | idea | by | chance | cost | |
|---|------|----|--------|------|-|
| 7 | Do our laws show geometry or only size?  Compare with false systems on 31 to 36 vertices, finite fields and complex systems | O9 F7 | 70% | 5 to 8 h; 10 | chosen |
| 8 | Equality seems to occur only for an odd number of rays: why? | O6 | 25% | 4 h; 1 | chosen, with 7 |
| 9 | Pairs - bases - rays + 1 counts independent loops; for each value there are finitely many completed systems, so prove a weaker bound for systems of any size | F6 | 60% for graphs, under 1% for 23 | 2 days; 20 to 300 | chosen |
| 10 | The least pairs - bases - rays for each *type* of the paper | F10 | 50% a table, 3% a proof | 10 h; 5 to 50 | chosen, with 9 |
| 11 | The fewer colourings a set has, the higher the number: is there a law for every number of colourings? | F8 | 25% | 4 h; 5 | chosen, with 9 |
| 12 | Prove it for disjoint bases and flat systems from the greedy constants of round 6 and a matching rule that prefers shared rays | O8 O10 | 60% simple cases, 7% all | 10 h; 20 | chosen |
| 13 | The same number in dimension 4, where the smallest system is known; Peres's 24 rays and the 18 and 20 in it all give 12 | F6 F9 F10 | 50 to 90% a lesson, 20% a proof in dimension 4 | 4 to 8 h; 5 | chosen |
| 14 | Systems proved by parity alone, from two blocks of an odd number of bases; a block of at most 21 bases would refute the rule | F7 | 8% | 3 h; 1 to 10 | chosen |
| 15 | Use the rule as a filter in a search for 28 to 30 rays | O8 O10 | 2 to 3% a system | 4 h; 60 or more | |

The lower bound
---------------

| # | idea | by | chance | cost | |
|---|------|----|--------|------|-|
| 16 | Seeds: every system contains a part that is not 3-colourable, such as the 13 rays of Yu and Oh.  List the small ones that embed; each is a start for a search | F6 F9 | 70% the list, 5 to 10% a bound | 12 h; 50 to 200 | chosen |
| 17 | Learn every forbidden graph in a failed completion, not only the first | O6 | 25% for a factor 3 | 6 h; 20 | chosen |
| 18 | Solve structures that differ in one base together | O6 | 15% | a day; 10 to 30 | chosen, with 17 |
| 19 | No ray with 9 or more neighbours on at most 30 rays: give it colour 1 and study what is left | O6 | 25 to 40% | 2 days; 10 to 100 | |
| 20 | Count all third rays, as Pavičić does; structures with few bases then drop out | F6 | 60% for 33, 25% for 36 | a day; 50 to 500 | |
| 21 | Gauss's pentagram: every ring of five rays gives equations in positive numbers, so embeddability can be tested with intervals | F8 | 25% for most candidates, 10% a faster search | 6 h; 1 | chosen |
| 22 | The exact limit of averaging arguments for the number of bases, by linear programs | O8 | 85% a table | 1 h; 5 | |

Smaller systems
---------------

| # | idea | by | chance | cost | |
|---|------|----|--------|------|-|
| 23 | All systems that grow from a base and one ray: special positions as points where curves meet, with no field chosen beforehand | F10 | 2% a system, 60% a clean negative | 12 h; 20 to 300 | |
| 24 | The smallest system without the 13 rays of Yu and Oh, inside known sets | F7 | 75% a table | 4 h; 10 | chosen, with 6 |
| 25 | Complex systems on 28 to 30 rays | O6 | 5% | 6 h; 10 | |

Neighbouring questions
----------------------

| # | idea | by | chance | cost | |
|---|------|----|--------|------|-|
| 26 | A bound on the number of bases over C (at least 7 by a quick calculation), and real systems with fewer than 16 | O9 | 70% and 10% | 10 h; 25 | |
| 27 | Slanted systems: replace a ray by a line and a plane.  28 is published; probably fewer suffice, which would limit a class of proofs | O7 | 75% | 2 h; 5 to 40 | |
| 28 | A game: I name a base, you say which ray is 1.  Conway-Kochen needs 5 questions, Peres 6; can it be 4? | O7 | 65% | 1 h; 1 to 10 | |
| 29 | The smallest set with exactly one colouring, a sudoku on the sphere; between 23 and 30 rays | O10 | 85% | 3 h; 10 | |
| 30 | The smallest colourable set in which three independent rays are never 1; at most 26 rays | F8 | 60% | 8 h; 50 to 500 | |
| 31 | The system with the shortest proof by cases, not the fewest rays | O10 | 25 to 30% | 6 h; 20 | |
| 32 | Systems over number fields of odd degree: residues colour them as over Q | O8 | 45% | 2 h; 10 | |
| 33 | More on rigidity: a ray and its neighbours never cut a smallest system; second realisations by counting with signs | O7 F9 | 35 to 60% | 2 to 6 h; 5 to 20 | |
| 34 | Is deciding embeddability in R^3 as hard as solving any polynomial system?  Listed as open in a survey | F9 | 35% | 12 h | |
| 35 | The smallest graph that needs an irrational coordinate, with a hand proof | F7 | 60% | 5 h; 3 | |

How the ten were chosen
-----------------------

By chance times payoff, and so that a failure also teaches something.
Two formulas were checked first in the main session: Gauss's relation
(numerically) and the count for parity blocks (by hand).  Idea 7 comes
first in weight: the real sets have at least 31 rays and the candidates at
most 28, so the evidence for the rule of 23 may only show size.  Good
ones left for later: 4, 23, 26, and for the website 28 and 29.

Dropped by the agents themselves
--------------------------------

 * **Known or tried here:** the rule of 23 as a constraint on the slow
   structures; signs inside the solver; folding back to 31; cutting
   critical sets out of larger ones; clauses carried from one structure to
   another; repairing candidates.
 * **Uses the graph only, so stops near 20**
   ([limits](../writeup/limits.md)): zero forcing, semidefinite rank,
   independent transversals, cutting-plane rank, relaxations of colouring.
 * **Covering by topology** (Helly, nerves, Lusternik-Schnirelmann): the
   covering numbers are 3 or 4.
 * **The form x^2 + y^2 - z^2** (four agents): colour the vectors of
   negative norm 1, and everything is coloured.  So a proof must use that
   the inner product is positive, not only that numbers are ordered.
 * **No mechanism found:** turning over a part by a half-turn (no such
   part in known systems); gluing three sets that force a 0 (each is
   nearly a whole system); a random density matrix in place of a random
   direction; quaternions (27 of 31 candidates of order 25 still do not
   embed, numerically).
 * **Not worth it now:** a full certificate for order 27 (2000 core-hours
   or more); the largest number of pairs on n rays; consequences for games
   and channels.
