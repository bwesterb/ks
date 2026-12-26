Nineteenth round (25 December): ten ideas worked out
====================================================

[index](../IDEAS.md) | [previous](18-proposals.md) | [next](20-checked-searches.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Ten ideas of [round 18](18-proposals.md), each worked out by one agent
(G1 to G5 Fable, P1 to P5 Opus), and the search for systems that contain
the 13 rays of Yu and Oh.  Raw work in `~/ks-results/agents/round19` and
`~/ks-results/agents/yo13`.  "Checked" means recomputed or read through
in the main session.  The bound stays 28, provisionally.

1. Systems that contain the 13 rays
-----------------------------------

A program that starts from the 13 rays, with their coordinates, and adds
bases and pairs.  It covers critical systems (no ray can be left out).

| rays | structures | systems |
|------|-----------:|---------|
| 20 to 25 | | none |
| 26 | 4,352,318 | none |
| 27 | 20,746,998 | none |
| 28 | 105,049,453 | none |

 * The argument that nothing is missed: checked.  A second agent reviewed
   the program without seeing the first one's report first: rebuilt it,
   compared it with brute force on small orders, hid 340 real sets in it
   (all found) and planted 19 errors.  Fourteen were caught; of the other
   five it argues that they cannot lose a system.
 * Order 29, also none: [round 20](20-checked-searches.md).
 * It says nothing about systems without the 13, so it gives no bound.

2. The rule of 23, from all sides
---------------------------------

Write q for pairs - bases - rays.  The conjecture of
[round 17](17-motions-and-left-field.md) is q >= 23 for real systems.

![What is known about the least value of pairs minus bases minus rays, for graphs, for systems and for each test](../writeup/img/rule23-ladder.svg)

 * **Partly size** (P1).  Among false graphs of 31 to 36 rays, 47 to 98%
   per order break the rule, so at equal size it does say something.
   At 41 to 46 rays at most 3% do.
 * **False over C** (P1): a critical system over Q(sqrt -2) with 43 rays,
   93 pairs and 31 bases has q = 19; another has 18.  Checked: the graph,
   not the coordinates.  And false in dimension 4 (G4): a critical set of
   62 rays goes the other way.
 * **A counterexample would be small** (G2).  In a critical system the
   number of rays is at most 6q.  Leaving out a ray never raises q, unless
   another ray loses its last pair.  Both checked.
 * **Graphs alone give exactly 7** (G2, complete enumeration, one
   program).  Connected real systems have q >= 8; this uses the bound 25
   of Li and Ganesh and the inequality of [bases.md](../writeup/bases.md).
 * **Bases that share no ray** (G3): q >= 21, by the greedy rule and its
   table of constants, which is computed and not certified by others.  For
   flat systems q plus the number of shared rays is at least 21.  The
   method cannot give more than 22.  Checked: the constants of all 84
   patterns.
 * **Adding all third rays** does change q when some of them coincide or
   are orthogonal: Conway-Kochen goes from 23 to 27 (G2).  So "2 bases -
   rays" is right only with every third ray counted as a new ray.
 * Equality occurs only at an odd number of rays among critical systems;
   unexplained.

3. Products of sines
--------------------

G1 started from Gauss's pentagram and found a test that refutes 1777 of
the 1781 candidates.  ZchengH20 had published it on 13 December.  See
[embeddability.md](../writeup/embeddability.md#4-products-of-sines).
Checked with a second program.

4. Proofs by counting alone
---------------------------

G5 looked for blocks with an odd number of bases in which every ray but
one lies in exactly two bases.  One exists with 45 bases and 68 rays
(numerical, errors below 1e-19 after refinement; the incidences are
checked).  Two of them give a system of 136 rays that is uncolourable by
counting, with q = 45.  None was found with 17 bases or fewer.  The small
gadget and the mirror step are those of Voráček and Navara (2021); the
smaller gadget on 18 rays and the explicit block seem to be ours.

5. Seeds
--------

P2 listed the real sets that are not 3-colourable but become so when any
ray is left out, up to 17 rays: 153 of them.

| rays | 13 | 14 | 15 | 16 | 17 |
|------|---:|---:|---:|---:|---:|
| seeds | 1 | 0 | 1 | 24 | 127 |

The one on 13 rays is Yu and Oh's.  Each has one realisation.  Every
system contains a seed (Arends), so a system without the 13 contains one
of the other 152 or has only seeds of 18 rays and more.  One run of
`geng`; the list has not been recomputed.

6. Our own search tested with other graphs
------------------------------------------

P3 compared with the archive of ZchengH20 and with 21,675 graphs from
finite fields: no mismatch.

 * All 19,197 classes of their graphs on 26 rays contain a graph of our
   library or are among our candidates; 12 of our 1067 candidates are on
   their list.  Checked: the 12, and a sample of 240 of their graphs.
 * Of 3907 planted graphs the program of order 27 found 3901 within the
   time limit; four of the other six with more time, two only with half of
   the variables fixed.

7. How much do we see when we look for smaller systems?
-------------------------------------------------------

P5 hid known systems.  **The searches find Conway-Kochen and its
relatives, and never Peres** (0 of 962 runs over Q(sqrt 2)).

 * Of our 180 real critical sets on 31 to 36 rays all but Peres share at
   least 20 rays with Conway-Kochen.  So "60 of 60 contain the 13 rays"
   and part of the evidence for the rule of 23 rest on little more than
   two independent examples.
 * Finding nothing on 28 to 30 rays says little about systems unlike
   Conway-Kochen.  The exhaustive results are not touched by this.
 * P1 has real systems without the 13 rays over cubic fields, with 41 and
   42 rays (numerical).

8. Order 28 faster?
-------------------

P4: learning more from each failure hardly helps, because the time goes
into refuting colourings and not into failed graphs.  Our first
measurement, that sine products give shorter clauses, compared with the
first library graph found; against the shortest one they are longer (6.5
against 5.2 pairs).  A different choice of the next pair (one from the
open colouring clause with the fewest open pairs) gives 1.3 to 1.9x, less
at higher orders.  Guess for order 28: 1500 to 1800 CPU-hours instead of
2400.  The change has had no second look and is not in use.
