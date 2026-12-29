Thirty-fourth round (29 December): more hand proofs in Lean
===========================================================

[index](../IDEAS.md) | [previous](33-the-pattern-rule.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Five agents put the hand proofs of [round 32](32-forcing-a-zero.md) and
[round 33](33-the-pattern-rule.md) into Lean, looked for mistakes and tried to
generalise.  Every package was compiled again from nothing and the main statements
were compared with the text.  The files are in
[`lean-structure/`](../lean-structure/README.md).  The bound stays 29, and the
completeness of our lists is still not in Lean.

![Five drawings, one for each group of theorems](../writeup/img/five-theorems.svg)

| folder | what is proved |
|--------|----------------|
| `Cutting/` | without its own bases a ray is always 0; no colouring exactly if the three rays of a base are all forced to 0; the other bases cover the circle of 45 degrees |
| `PatternRule/` | the pattern rule, the three numbers from space, and 55 graphs that have no rays in space |
| `OneMistake/` | a mistake can be moved from base to base; islands are convex; the repair recipes satisfy the condition on the weights |
| `ThreeLoose/` | the score lemma; 14 to 43 extra right angles for 11 bases on 29 rays with exactly three loose ones |
| `FourGraphs/` | the four graphs of round 32 that needed formulas are not embeddable |

1. Mistakes in the hand proofs
------------------------------

Four, all corrected in the text of rounds 32 and 33.

| what we wrote | what is true |
|---|---|
| swapping along a chain moves the mistake | everything joined to the chain must be swapped too |
| just outside the circle of a ray v more bases fail than contain v | not where that circle touches the circle of a ray at a right angle to v |
| a smallest system has a colouring with one mistake | proved if some ray lies in only one base, as with 11 bases on 29 or 30 rays |
| rays with three right angles never close a ring in a critical graph | only without a ring of four: four points, all joined, are a counterexample |

None of them touches the pattern rule or a bound.

2. What became more general
---------------------------

 * *Loose bases.*  If all right angles at a loose base are needed, then without that base no
   outside neighbour of its rays is forced to 0.  "Loose" matters: in Conway-Kochen a base that shares
   a ray has a neighbour that stays 0 without it.  For every needed base, loose or not, each ray has
   at least one neighbour that is set free.
 * *Scores* work for any number of loose bases, if each has a ray without a right angle to the
   others.
 * *At most 43 extra right angles* also holds for 12 bases on 30 rays that form six bow-ties.
 * *Weights* that satisfy (∗) exist exactly if the graph has no colouring, and an exclusion
   passes to every graph that contains the excluded one.
 * *The four graphs* need only 8 to 10 pairs of rays to be different, not all.  Some are
   needed: with coinciding rays all right angles can hold.  Without its last right angle each of the four fits in space.

3. What is still outside Lean
-----------------------------

 * That a forced 0 needs 20 rays.  Lean has the four hardest graphs; the list of all graphs up to 19 rays and
   the certificates of the others are computer results.  Where the number is used it is a hypothesis.
 * At least 27 extra right angles: that rests on a computed table.  Lean has 14.
 * The true second and third number of the pattern rule.  With the numbers proved in Lean two of the 17
   hardest graphs stay open there; a slightly sharper area would close them.  Outside Lean both have a
   certificate, 0.94 and 0.95.

A warning for later work: "a forced 0 needs k bases" can be read for sets of rays with
all their bases, or for any list of bases.  For k = 7 we have both.  The counting in round 32
uses the second.
