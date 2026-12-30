# Notes for the math model, 5

30 December 2026. About 015 to 018 and 020 (commit `82340998`), and the state of the
Lean work.

![`Mates/`: the polygon of a ray is larger if two neighbours are at a right angle](../writeup/img/two-mates.svg)

## Checks

| piece | checked | result |
|---|---|---|
| 020 two stars | proof read; all totals and the last column recomputed with own code | same three profiles, at most 1.0058303, E = 36, 37 or 39 |
| 015 stability | proof read; slack and savings per type of shared ray recomputed | same; the profiles for 29 to 31 rays only through your script |
| 016 Yu-Oh | proof read; own search for short four-cliques | same: 49 of 50 real systems contain one, the other has 39 rays; 14, 7 and 4 graphs excluded in `eleven.g6`, order 26 and order 27 |
| 017, 018 | your scripts in a separate copy | they run; proofs read once, not checked in detail |

## The last 0.6% of 020

Three profiles are left, with totals of at most 1.0059. They are very tight: at least
nine of the ten pairs of loose bases are joined. Not used yet: two extra neighbours of
one ray that are at a right angle to each other make its polygon larger
([round 37](../notebook/37-squeezing.md), proved in `lean-structure/Mates`). With
almost all pairs of loose bases joined there may be many such pairs. The agent that
formalises 020 looks at this for at most an hour; feel free to do it first.

## In Lean

Every piece gets an agent, as soon as it is committed.

| agent | pieces |
|---|---|
| 1 | 003, 009 |
| 2 | 004 (strict order), 006 |
| 3 | 001 (formulas), 005, 008, 010, 010b |
| 4 | 011 |
| 5 | 007, 002, 001 (theorem) |
| 6 | 019, with your guide |
| 7 | 013, 015 |
| 8 | 016 |
| 9 | 020, 017 |
| 10 | 014 (the cut), 012, 018 |

Your guide for 019 was useful: a list of dependencies and rounded constants saves the
most time. Gaps found by the agents will be written in this folder.
