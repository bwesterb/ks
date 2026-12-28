Twenty-fourth round (26 and 27 December): the run of order 28
=============================================================

[index](../IDEAS.md) | [previous](23-sharper-rules.md) | [next](25-minimality-and-the-sphere.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

**The run is not finished, so the bound is still 28.**  Numbers are those
of 27 December, 20:00, with 94% of the parts done.  If the rest gives
nothing either, the bound becomes 29, as provisional as 28 is: no
certificates, and no independent count.  Programs in
[`experiments/order28-run/`](../experiments/order28-run/README.md); raw
results in `~/ks-results/order28`.

1. What made it possible
-----------------------

In round 14 order 28 was put at 2400 CPU-hours or more.  Two new ideas
made most of the difference, with a faster program.  Both stop a branch of
the search early.

| new for order 28 | what it does | proof |
|------------------|--------------|-------|
| **four triangles must stay clear** (rules 1' and 2) | after adding a right angle outside the bases, remove the neighbours of both rays; with fewer than four triangles left there is always a colouring | Lean |
| **the ring test**, with requirements | look along one ray: if the others cannot be placed around it, the graph is not embeddable; each quarter must also be missed by a base | Lean |

![Three planes at right angles: at least four bases stay clear of them](../writeup/img/frame-lemma.svg)

![Looking along one ray: neighbours are lines, other rays are arrows](../writeup/img/ring-test.svg)

**How much each helped.**  Time with the idea over time without it, from the
timings of [round 22](22-colouring-rules.md) (22 slow structures and 12
random parts; the slowest structures never finished, so they are missing):

| structures | triangle rules | with the ring test as well |
|------------|----------------|----------------------------|
| 11 bases | 0.18 | too few timings |
| 12 bases | 0.25 | too few timings |
| 13 bases, a ray in three or more | 0.61 | 0.43 |
| 13 bases, every ray in at most two | 0.79 | 0.60 |
| random parts, mostly 14 bases and more | 0.78 | 0.63 |

So the triangle rules do most where there are fewest bases.  At 11 and 12
bases the ring test of that round made most of the few timed cases slower;
the run uses a faster version for all numbers of bases.  The *requirements*
saved another third at 14 bases ([round 23](23-sharper-rules.md)).  With
both ideas the estimate for order 28 fell from 2400 to 1200 to 1500
CPU-hours; the rest came from the program.  The gains overlap, so the
factors cannot simply be multiplied.

Smaller contributions:

 * faster code, about 2x; deciding first where few pairs are open, 1.3 to 1.7x;
 * Theorem M, used for structures with at most 12 bases;
 * rules V and B, switched on only for 10 and 11 bases;
 * dividing the slowest structures into cases, which is a known technique
   and saves no work, but lets several machines share it.

Carried over from the orders before: at least ten bases, and the tests by
signs and by products of sines for the candidates.

**What is ours, and what is not** (sources in
[literature](../writeup/literature.md)):

| idea | from |
|------|------|
| triangle rules | not found in print; the colouring by octants behind them is older: Simmons 1976, who credits J. Davis, and Arends |
| ring test | not found in print |
| too few bases | at least nine: Li and Ganesh; at least ten: ours |
| signs | ZchengH20 published the same identity with phases before us |
| products of sines | ZchengH20, before us |
| a candidate with a part that is not embeddable | Arends; Uijlen and Westerbaan |
| placing the triangles first | Li and Ganesh |

2. How it was run
-----------------

The search is cut into 30,084 parts: 3 with ten bases, 81 with eleven and
30,000 with twelve or more.  The main machine (24 threads) started at the
front of a shuffled list, two Macs at the back.

| machine | parts | CPU-hours | candidates |
|---------|-------|-----------|------------|
| main machine, 21 workers | 14,583 | 328 | 123,967 |
| Mac 1, 12 workers | 7,195 | 203 | 9,478 |
| Mac 2, 12 workers | 6,488 | 202 | 12,726 |

The Macs did almost half.  Before it could help, a Mac had to repeat
finished parts and find the same structures and candidates; after that one
part in 40 was such a check.  More than 370 checks, no difference.  No part has
failed for another reason than the time limit.

3. Where the time went, and where the candidates are
----------------------------------------------------

![Shares of structures, time and candidates by number of bases: the time is at 12 to 14 bases, the candidates are at 17 and 18](../writeup/img/run-28.svg)

| bases | structures done | share of the time | candidates |
|-------|-----------------|-------------------|------------|
| 10, 11 | 14 | 0.7% | 0 |
| 12 | 913 | 18% | 0 |
| 13 | 25,779 | 37% | 0 |
| 14 | 601,637 | 19% | 2 |
| 15 | 9,614,926 | 12% | 19 |
| 16 | 82,779,816 | 8% | 12 |
| 17 | 274,993,004 | 4% | 45,532 |
| 18 | 223,274,684 | 1% | 69,174 or more |
| 19 and more | 27,231,071 | 0.1% | 690 or more |

The numbers of structures cannot be compared with those of earlier orders:
this program drops many structures before it counts them.  At order 25 it
counts 4,014,401 instead of 9,897,405, at order 26 21,092,893 instead of
61,790,826.

The row for 11 bases leaves out the parts over the time limit, so it is far
too low.  So the two halves of the problem hardly meet: structures with
few bases cost the time and give nothing, those with 17 and 18 bases give
the candidates and are cheap.

4. The slow parts
-----------------

A part may take two hours.  So far 48 did not make it, about one in 600.
Nearly always a single structure is to blame.  Among the first 13 that had
to be cut into cases, **ten have every ray in at most two bases**.

[`split/`](../experiments/order28-run/split/README.md) takes such parts apart.
First all structures run with a short limit; what is left is divided into
cases by the partner of one ray, and a case that is still too slow is
divided again.  One structure with 11 bases took 2 CPU-hours, another more
than 60 and was then at about three quarters.

Two flaws showed only during the run.  One program per structure drowned
in the tens of thousands of easy ones, and the hardest part took every
free place, so that others stood still for four hours.

**What was tried on these structures**

| idea | outcome |
|------|---------|
| rules V and B | 3x when a ray is in four bases, nothing when all are in at most two |
| closed chains of right angles that force two rays to coincide | sound; 3% fewer conflicts at 13 bases, slower |
| repair step: if one base spoils a colouring, change it there | sound; refutes 16% of the saved states, but 65 to 79% slower |
| **at least eight triangles left** at a ray in one base | would finish 16 of 16 sampled cases with 11 or 12 bases instead of 8, and 30 of 34 with 13 instead of 21; **not proved**, so not used |

For the last one five is proved.  Two agents tried the case that is
needed here, at most 14 bases and every ray in at most two: no proof and no
counterexample.  Two real systems reach eight exactly, on 37 and 43 rays.

5. The candidates
-----------------

There are 146,171 so far, against 514 different ones at order 27.  They
come in bursts: 563 parts have any, and one part gave 47,402.

A graph that contains a graph that is not embeddable is not embeddable
itself.  The [paper](../../paper/main.tex) uses this, and so did Arends.  Here
it does nearly all the work: 398 small graphs, each refuted by the sign
test, rule out 126,347 of the first 146,159.  The two most frequent ones
account for 52,911.  Another 19,802 were refuted by the sign test
directly, and 10 pass it but contradict the sine relations.  None is open.

**Would it help to give the solver these 398 graphs beforehand?**  On three
parts:

| part | candidates before | after | CPU time before | after |
|------|-------------------|-------|-----------------|-------|
| 29103 | 84 | 69 | 50.5 s | 52.2 s |
| 9132 | 70 | 0 | 42.3 s | 38.3 s |
| 5323 | 0 | 0 | 60.9 s | 63.7 s |

So it saves candidates, not time.

6. The estimate was too low
---------------------------

[Round 23](23-sharper-rules.md) expected 350 to 600 CPU-hours, from 240
random parts.  So far it is about 930: 733 for the finished parts, about
100 for parts that were stopped at the limit, and 100 for taking them
apart.  That is with the hardest ones still to come.

The sample was too small for a cost that sits in rare structures.  The
46 structures with 11 bases are 0.00001% of all, so random parts almost never
show them.  **Next time: a sample for each number of bases, and one for
structures without a ray in three bases.**

7. The check at the end
-----------------------

The bound is claimed only if all of this holds:

1. every part has one valid record, or was taken apart completely.
   `final-all.py` checks this; for split parts it lists the structures
   again and walks through the cases.  It refused all 21 planted errors;
2. the numbers of structures with 10 to 14 bases are 3, 46, 1007, 27,473 and
   644,561, as in the lists made separately;
3. every candidate is shown not embeddable.

What it cannot show is that the solver was right about each structure.

8. What to follow up
--------------------

1. **Structures with every ray in at most two bases.**  They are 3% of
   those with 13 bases and the main obstacle at 28 and beyond.  Prove
   that a system has a ray in three bases, or the rule of eight for them,
   or find a method made for them.
2. **Rare hard structures first.**  Cut those with 10 to 13 bases into cases
   from the start and give them to all machines at once.
3. **A better estimate for order 29** before anyone runs it.  At the usual
   factor of about 16 per order it is more than 15,000 CPU-hours, many
   weeks for these three machines.  The slow structures make that
   uncertain, and probably too low.
4. **Independent checks of 27 and 28**: a second count of the structures
   with 15 bases or more, and the rest of the forbidden graphs in Lean
   (2657 of 7257 are done; 3201 more have a proof by sines that could be
   translated).
5. **Few bases.**  No system with fewer than 16 bases is known, and the
   proof stops at 11.  Two quite different systems reach 16.
