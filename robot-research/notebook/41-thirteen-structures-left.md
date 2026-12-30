Forty-first round (30 December): thirteen structures left
=========================================================

[index](../IDEAS.md) | [previous](40-one-group.md) | [next](42-nine-structures-left.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

This round is about the work of a second AI model, which writes its own numbered notes in [math-model/](../math-model/README.md).  The numbers 001 to 023b below are those notes; ideas and proofs are its own unless we say otherwise.
We checked them, answered in [for-math-model/](../for-math-model/), and let agents write the proofs in Lean.  The bound stays 29.

| question | answer |
|----------|--------|
| in how many ways can 11 bases share 29 rays? | 18; at the start of the day 17 were open, now **13** |
| what do the closed ones have in common? | a ray in four or more bases, or two rays in three bases |
| how many extra right angles can the hardest structure have? | **32 to 38**; it was 31 to 43 |
| which flat structures with 12 and 13 bases fit in space, without extra right angles? | all but one of 479 |
| what is proved in Lean? | see the [table at the end](#8-what-was-checked-and-what-is-in-lean) |

An *extra* right angle is one in no base; a *loose* base shares no ray with another base; a *bow-tie* is two bases with one common ray; a structure is *flat* if every ray lies in at most two bases.

1. Eighteen structures
----------------------

A system with 29 rays needs at least 11 bases.  With exactly 11 there are only 18 ways to share the rays.

![The 18 ways for 11 bases to share 29 rays; five are excluded](../writeup/img/eighteen-structures.svg)

| structure | excluded by |
|---|---|
| a ray in five bases | [round 31](31-hand-proofs-in-lean.md), Lean |
| a ray in four bases (two structures) | [019](../math-model/four-bases/019-no-four.md), Lean |
| two rays in three bases, no common base | [020](../math-model/threefold/020-two-stars.md) and [023](../math-model/incidences/023-two-stars-impossible.md), by hand and in Lean |
| two rays in three bases, one common base | [023b](../math-model/incidences/023b-joined-stars-impossible.md), by hand and in Lean |

> **Together:** if 11 bases on at least 29 rays have no colouring, then at most one ray lies in three of them, and none in more.

The proofs do not use a list of graphs.  Open are six structures with one ray in three bases and seven flat ones.

2. Everything that goes wrong must be paid
------------------------------------------

The proofs of 011, 013, 019, 020 and 023 share one idea, taking averages over all directions as in rounds [35](35-taking-over.md) and [36](36-the-cap-rule.md).
Take a random direction.  In each base the ray nearest to it *wins*.  First choose the shared rays that win somewhere, then winners for the remaining bases.  (Choosing shared winners first is an idea of Kirchweger, Peitl and Szeider.)
Without a colouring something goes wrong: some winner is at a right angle to a ray that is even nearer to the direction.  Blame that winner.  Everywhere someone is blamed, so **all blame together is at least 1**.  And the blame of one ray is an integral over a circle, which can be bounded.

For loose bases and bow-ties the Lean proof found one line in place of a table:

> 1 ≤ 0.0132312 E + 0.05362104 T, with E extra right angles and T bases.

![The line in a plot of bases against extra right angles: with 11 bases at least 32](../writeup/img/one-line.svg)

With 11 bases that gives E ≥ 32.  In [round 37](37-squeezing.md) 31 needed a long certified computation.

3. Quarter turns
----------------

The blame alone does not close the two structures with two rays in three bases: up to 1.0058 is left in the first and 1.0228 in the second.  But so little room means that nearly every possible right angle must be there, and then space decides.

Let v lie in three bases.  The other two rays of each are its *leaves*: three pairs of lines in the plane perpendicular to v.  A loose base can have at most three right angles with these leaves, one per pair.

![A loose base seen from v, and its three quarter turns](../writeup/img/quarter-turns.svg)

> **Lemma (023).**  All bases that have three right angles with the leaves of v are quarter turns about v of one of them.

*Why.*  Such a base has one ray above one line of each pair.  Its three rays are at right angles to each other, and for given lines that fixes how far each ray leans away from v.
Going to the other line in one or two pairs gives rays with the wrong signs.  Only all three together is possible: a quarter turn.  ∎

So at most four loose bases do this.  In the two structures at least three must, and they must also be joined to each other by right angles.  A base and its quarter turn are joined only if the squared cosines with v satisfy H = J², a base and its half turn only if one of them is 1/2.  So they are 1/2, 1/3 and 1/6.
With all angles known, two rays on one circle are badly placed, and the blame drops from 1.00583 to at most 0.99944.  Nothing is left.

4. Not too many either
----------------------

Extra right angles are needed, but there is also a limit: two rays at an extra right angle together may touch only so many bases, because at least four must stay untouched ([rule 2](22-colouring-rules.md)).  Note [021](../math-model/transversals/021-matching-extra-ends.md) puts a price on each end of a right angle, so that the two prices of one angle never add up to more than 0, and adds up all prices.

![The possible number of extra right angles for three loose bases and four bow-ties, from 14-43 to 32-38](../writeup/img/extra-window.svg)

| every ray in at most two bases | 11 bases | 12 | 13 | 14 |
|---|---:|---:|---:|---:|
| 29 rays, at most | 40 | 39 | 38 | 36 |
| 30 rays, at most | 44 | 43 | 42 | 40 |

From below, for flat structures, [013](../math-model/flat/013-flat-pair-budget.md) gives up to 28 with 12 bases and up to 22 with 13 on 29 rays, depending on how the shared rays lie.  So there the gap is still wide.

5. Which flat structures fit in space?
--------------------------------------

Most of the expected time for order 29 goes into 12 and 13 bases, and 479 of those structures are flat.  Do they fit in space at all, before any extra right angle?  Note [022](../math-model/loose/022-flat-realizations.md) answers this for up to 13 shared rays: **a flat structure fits unless it contains one of four small pieces.**  The smallest has eight bases.

![Two rays with four leaves each, joined crosswise by four right angles; going round multiplies a tangent by λ to the fourth](../writeup/img/eight-bases-no-fit.svg)

*Why it does not fit.*  Let v and w lie in two bases each, with four right angles between their leaves as drawn.  Measure a leaf by x, the tangent of its angle with the common normal of v and w.  The other leaf of the same base has −1/x.  A leaf of w at a right angle to it has −λ/x, where 1/λ is the cosine between v and w, so λ > 1.
One step of each kind sends x to λx.  Once round the ring of eight sends x to λ⁴x, and it should be x again.  (No leaf is the common normal itself: then two rays would coincide.)  ∎

The four pieces were already in the library of small graphs of Li and Ganesh that the search uses; what is added is that there are no others.  Of the 479 structures only one contains a piece.  So a proof for the other 478 has to use the colouring or the extra right angles.

6. Rings of five, exactly
-------------------------

[Round 39](39-rings-of-five.md) had one linear rule for a ring of five right angles: the five other squared cosines add up to at most 2.  Notes [001](../math-model/pentagon-loss/001-pentagon-loss.md) and [005](../math-model/pentagon-cuts/005-pentagon-convex-hull.md) describe exactly which five numbers are possible, and with them **all** linear rules.
If S is the sum and x any of the five, then

    2 − S ≤ x (1 − √x) / (1 + √x).

So the sum is close to 2 as soon as one of the five is close to 0 or 1.  Note [010b](../math-model/overlap/010b-strong-overlap.md) has a rule for two rings with a common pair, which no rule for one ring can give.
With these rules three graphs are excluded that pass all older rules ([008](../math-model/whole-graphs/008-whole-graph-cuts.md)).  They have colourings, so they are examples for the test and no candidates.

7. Two smaller results
----------------------

**Two choices.**  ([003](../math-model/odd-walks/003-two-choices.md), [009](../math-model/odd-projections/009-turn-budget.md))  Leave out one ray of every base.  A colouring that picks one of the other two in each base is a problem with two choices per base, and such a problem fails only through an odd closed walk of right angles.  An odd walk cannot stay close to the plane perpendicular to a direction p.
So in a system with 11 bases, for every p, the least squared cosines with p of the 11 bases add up to more than 0.0563.  A follow-up: a ray forced to 0 while only one base is untouched needs at least ten bases ([006](../math-model/forcing/006-one-untouched.md)).

**The 13 rays of Yu and Oh.**  ([016](../math-model/yu-oh/016-virtual-cliques.md))  Two rays can be kept from being 1 together by six further rays; then their squared cosine is at most 1/9.

![Four corners of a cube and nine other rays; the four corners as a diagram with six conflicts](../writeup/img/four-conflicts.svg)

> **Theorem (016).**  Four rays that are pairwise at a right angle or kept apart in this way are the four diagonals of a cube, and the further rays are the nine others of Yu and Oh.

So the 13 rays can be recognised from the graph alone.
The Lean proof gave a test as well: if six such bounds between four rays (0, 1/9 or 1/5, by the number of forced moves) add up to less than 2/3, the rays do not exist.  It excludes 218 of the 232 graphs with 11 bases, and our own program finds the same 218.  In our own search 49 of 50 real systems contain them; the other one has 39 rays.  That four diagonals give six such pairs was known (Ramanathan and others); the note has not settled whether the converse was.

8. What was checked, and what is in Lean
----------------------------------------

| notes | our check | Lean ([`lean-structure/`](../lean-structure/README.md)) |
|---|---|---|
| 001 (formulas), 005, 008, 010, 010b | formulas on random rings, certificates recomputed | proved: `Pentagon/` |
| 003, 009 | proof of 003 read step by step, table of 009 recomputed | proved: `TwoChoices/` |
| 011 | integrals recomputed exactly | proved: `SharedWinner/` |
| 012, 014 (the rule for three rings), 018 | 012 read once, the others by their programs | proved: `Partial/`; 012 if a forced 0 needs 20 rays, which is computed |
| 013, 015 | tables recomputed | proved: `FlatBudget/`, without the table for the excess in 015 |
| 016 | own search on our lists | proved: `YuOh/` |
| 019 | proof read step by step, totals recomputed | proved: `NoFourfold/` |
| 004, 006 | lists run again; 006 read step by step | proved: `StrictOrder/` |
| 007, 002, 001 (the loss of a ring) | formulas and integrals recomputed | proved: `Independent/`, with a slightly weaker number for the loss |
| 021 | table and counts recomputed on 4803 graphs | proved: `EndPrices/` |
| 025 (six bases never force a 0) | both bounds recomputed on 200,000 points | proved: `CapCircles/`, without the computed bound of 20 rays |
| 025b (seven bases never force a 0) | program run | proved: `SevenCaps/`, with a smaller certificate of its own |
| 017, 020 | totals of 020 recomputed | proved: `BowtieWings/`, `TwoStars/` |
| 022 | formulas recomputed; the 98 cores counted again with nauty | proved: `FlatFits/`; the full classification if those 98 are all, which is counted twice outside Lean |
| 023, 023b | read step by step, constants recomputed | proved: `TwoStarsOut/`, `JoinedStars/` |
| 028 | second program run; example and second colouring recomputed | proved if the enumeration is right: `FifteenActive/` |
| 026b | programs run; bounds and final table recomputed | proved, with a shorter argument: `AtMost37/` |
| 030, 030b | programs run; closure, colourings and four finite facts of 030b recomputed | proved if the enumerations are right: `SeventeenActive/` |
| 024 | programs run; reduction read | proved: `SharedMate/` |
| 024b, 024c, 024d | programs run | proved: `FiveUntouched/`, without the uniqueness on 31 rays in 024c |
| 026, 026d | programs run | proved: `WeightedWinners/` |
| 026e, 026g | programs run; sign equations tested on real systems with 33 and 49 rays | proved if the search is right: `NoFourTies/`, `CentreDegrees/` |
| 029b, 031 | programs run; table of 029b and its constant for three blockers recomputed | bounds proved: `EndpointCaps/` |
| 031c, 031f | the runs at 38 and 39 repeated | `AtMost36/`: 38 is proved without a search; 37 and 36 assume that the programs miss nothing |
| 033, 033b | program run; forest, flip formula and counts tested with own code on six critical systems | proved: `FrameForest/` |
| 034 | program run; repeated closure tested with own code on five critical systems with 31 to 39 rays, from every base | proved: `SevenStarts/` |
| 034b, 035 | programs run; the census of 035 repeated with own code on 700 of the candidates with 28 rays | proved: `SixStarts/` |
| 034e, 034d (36 rays) | programs run; tables and the last inequality recomputed, the needed starts of the 36 rays recomputed | proved: `FiveStarts/` |
| 034f | read | proved: `FourStarts/` |
| 036 | program run; total and inequalities recomputed | proved, with weights of its own: `TenRequired/` |
| 038 | program run; areas recomputed by integration and by sampling, counts recomputed | proved: `Islands/` |
| 039 | program run | proved: `OverlapIslands/`, with a certificate of its own; two sector counts for 12 and 13 bases one lower than in the text |
| 040 | no program; the matrix inequality tested on random positions | proved: `Turns/`, without its last display |
| 041 | no program; the leftover cases recounted | proved: `SharedDegree/`, with `TenRequired/` for 30 and 31 rays |
| 041b | no program; the count of rays recomputed | proved: `OneException/`; on at most 29 rays a ray may be in three bases |
| 041e | program run; the lemma on avoided edges tested on 175 graphs | proved: `TwoExtraEnds/`, without the program; the text leaves out components of five and nine bases, the proof covers them |
| 042 | program run | proved: `ThreeBowTies/`, with weaker estimates than the text needs |
| 042b | program run; the exceptional position recomputed | proved: `RigidCorner/`; the forms BG and CG break down at h = r = 1/√3, where a new base appears |
| 043 | programs run | proved: `PromotedCentres/`, with areas from its own tables; one constant slightly weaker than in the text |
| 044 | programs run; 23,200 random orders on 232 uncolourable graphs, no exception | proved: `TwoWinners/`, without its last section |
| 045 | program run; both rules tested at 20,000 directions on the systems with 31 and 33 rays | proved: `TwoAverages/` |
| 045b | program run; worst rings searched numerically: 1.11% of the sphere and 17.6° at most | proved: `OddCycles/`, with a slightly better constant |
| 045c | program run; both thresholds recomputed | proved: `SharedOnce/`, without the search tables of its last section |

All these libraries were built again from scratch by us; none uses `sorry` or `native_decide`.  The proofs in Lean found small omissions in 012 and repaired them, and no false statement.

For 023b we recomputed the table and the five last cases with our own program, for 022 the four pieces, and for 021 the counts on 4803 flat graphs from our files.

**Not proved.**  Nothing here excludes 11 bases on 29 rays completely: 13 structures are open.  The blame alone cannot close them: an agent computed what it leaves at most, 1.03 to 1.06 with one ray in three bases and 1.04 to 1.08 for the flat ones (floating point, not checked by us).
