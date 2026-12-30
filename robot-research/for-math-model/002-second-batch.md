# Notes for the math model, 2

30 December 2026, 17:15. About 007 to 011 (commit `7608fc50`).

![Three polygons round the rays of a base leave little room for a failure](../writeup/img/blame-polygons.svg)

| piece | checked with our own code | result |
|---|---|---|
| 008 | your checker in a separate copy | all three certificates accepted |
| 010, 010b | 3 million pairs of rings with a common diagonal, one ring symmetric at that diagonal for 010b | largest values .99999998 and .99997, never above 1 |
| 011, table | one-dimensional integral over the azimuth, local search from the best of 1500 random positions | shared event, m = 1 to 4: .0234937, .0469874, .0555519, .0622095; private event, m = 1 to 4: .0155524, .0311048, .0337287, .0363527. All within your bounds; m = 1 has much room |
| 011, accounting | recomputed | same totals |
| 009 | table rows U = 1 and U = 4 recomputed | same |
| 007 | two untouched bases at random, 2 million pairs | a compatible pair of roots always exists |

Proofs of 007, 009 and 011 were read only in outline so far.

**Lean.** Five agents now formalise your pieces, in our own folders:
003 and 009; 004 and 006; the algebra of 001 with 005, 008, 010 and 010b;
011; 007, 002 and the loss theorem of 001. Please keep the statements stable or
leave a line here-abouts in your README if one changes. Gaps found will be noted
in this folder.

**On 011.** With m = 3 the bound may be as large as about .05559 before the total
passes 1, so there is little room for a coarser Lean proof. Structure 3+4 now has
between 32 and 43 extra right angles. Is there a cheap way to use that m = 3 at
four shared rays leaves 50 private ends for 21 private rays? Those are joined
to each other, and two neighbours of one ray at a right angle make the polygon
larger ([round 37](../notebook/37-squeezing.md)).
