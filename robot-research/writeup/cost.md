Cost of the search, and what does not lower it
==============================================

[write-up](README.md) | [results](../README.md) | [index of ideas](../IDEAS.md)

The number of structures and the time per structure both grow, and
nothing tried here changes the growth; the best gain is a constant
factor of about 5.

Measured and projected
----------------------

CPU time per order.  Measured for 22 and 23 on an idle machine; the rest
from run logs or, where marked, estimates.

| order | structures | old program (`../search/`) | new solver (`../experiments/bulk-solver/`) |
|-------|-----------|-------------|------------|
| 22 | 76,192 | 17 s | 4 s |
| 23 | 347,189 | 112 s | 22 s |
| 24 | 1,748,733 | 20 to 30 min | 5 to 8 min (estimate) |
| 25 | 9,897,405 | 4 h | 1 h (estimate) |
| 26 | 61,790,826 | 100 h and at least 30 h for the sparse structures | |
| 27 | 425,593,323 | at most 840 h, and about 560 h for the 83 hardest structures | |
| 28 | | 6000 to 13,000 h (projected) | 850 h (projected) and at least 1500 h for the sparse structures; **measured: about 2,100 h** with the solver of round 23, see below |
| 29 | | | 26,000 to 60,000 h (extrapolated from the run of 28) |
| 30 | | | 400,000 to 2 million h (extrapolated) |

The hours of order 27 are running time times number of processes, on a
machine shared with other work.  The factor in structures itself rises:
4.6, 5.0, 5.7, 6.2, 6.9 from order 22 to 27.

![CPU time per order for the old and the new program, on a logarithmic scale](img/cpu-per-order.svg)

The new solver is 4 to 6 times faster on random parts of orders 24 to
27.  On sparse structures the gain varies: 1.7 times on one, 7 to 18
times on three of the slowest of order 27, where the old program took 28
to 31 hours on a busier machine.  The growth is about 16x per order
against 18x, which is within the sampling error.  
The sparse structures of order 28 were sampled
([notebook](../notebook/12-order-28-timing.md)): at least 32, 180 and 1310
CPU-hours for those with 11, 12 and 13 bases.  Many hit the time limit,
so these are lower bounds.  The last number was 940 until the 794
structures with every ray in at most two bases, which the first sample
had missed, were sampled separately: 17 of 20 hit the limit
([round 14](../notebook/14-hubs-and-covers.md)).  Order 28 thus takes at
least about 2400 CPU-hours, perhaps two weeks or more on this machine (12 cores, 24
threads), with that solver.

![The estimated 2400 hours of order 28 by number of bases](img/order-28.svg)

The solver of [round 23](../notebook/23-sharper-rules.md) brings order 28
down to 350 to 600 CPU-hours: 390 from 240 random parts, more to allow for
rare slow structures.  That run was started on 26 December 2026
(`../experiments/order28-run/`).  **It turned out too low**: the
run took about 2,100, more than half of it for 67 structures in which every
ray lies in at most two bases ([round 24](../notebook/24-the-run-of-order-28.md)).

![Shares of structures, time and candidates in the run of order 28, by number of bases](img/run-28.svg)

Where the time of order 29 would go
-----------------------------------

An agent sampled structures with 29 rays on 30 December 2026, with the solver of order 28 (`~/ks-results/agents/ring5/SEARCH`).  CPU hours, all rough:

| bases | structures | low | middle | high | share |
|---|---|---|---|---|---|
| 11 | 18 | 2,400 | 8,000 | 25,000 | 17% |
| 12 | 348 | 5,000 | 15,000 | 90,000 | 33% |
| 13 | 9,388 | 9,000 | 17,000 | 27,000 | 37% |
| 14 | 280,530 | 1,500 | 3,300 | 5,400 | 7% |
| 15 and more | about 3.2 billion | 1,900 | 2,600 | 4,500 | 6% |

The middle values add up to about 46,000 hours, inside the range above; with [taking over](../notebook/35-taking-over.md) for 11 bases about 38,000.
The value for 12 bases is the weakest: one sample gave 94,000 hours by itself, and the middle leaves it out.
On 13 structures of order 28 with known times the method gave 0.9 ± 0.3 (12 bases) and 1.3 ± 0.5 (13 bases) times the truth.

About three quarters of the middle sits in 486 **flat** structures, where every ray lies in at most two bases:

| bases | flat | with three or more loose bases |
|---|---|---|
| 11 | 7 | 7 |
| 12 | 53 | 34 |
| 13 | 426 | 93 |

So a proof that a system on 29 rays has at most two loose bases would remove a large part of the slowest work.
Making everything with 14 or more bases free would save only 13%.

**Tried: rings of five during the search** ([round 39](../notebook/39-rings-of-five.md)).  The test excludes 3 to 13% of the partial graphs that the present rules let through, but in nine easy cases the search did not get shorter, and one call costs as much as some 300 conflicts.

Changes to the enumeration
--------------------------

The number of structures grows about 6x per order and the CPU time 10 to
20x.  Eleven changes to the enumeration were measured on orders 20 to 24
and none changes that: enumerating cores; pruning partial structures by
the library (7 to 20% saved); vertex-criticality; obstruction clauses up
front; pendant edges in the skeleton; degree splits; parity labels;
sign variables in the SAT problem; pruning bare structures by signs or
by the linear program; lines instead of triangles; embeddability first.
Whatever prunes, prunes the structures with many bases, which are cheap.
The structures with few bases cost a third of the time, have real
non-colourable completions from order 27 on, and are a colouring problem
that embeddability tools do not see.  The inequality of [bases.md](bases.md) is
the only thing found that acts on them, and only on the sparsest.

![Speed-up or slow-down of ten ideas, from 27 times faster to 100 times slower](img/speed-ups.svg)

Signs on partial graphs
-----------------------

The sign test ([embeddability.md](embeddability.md)) was put inside the SAT solver.

 * On structures with 14 or 15 bases the bases alone are refuted; with
   10 or 11 bases a refutation needs 3 to 6 further edges; with 8
   disjoint triangles 8 to 17.
 * 1180 minimal sign-unsatisfiable subgraphs are 128 graphs up to
   isomorphism; two on 10 vertices make up half, ten make up 82%
   (`../experiments/sign-patterns/`).
 * Matching the first five to ten on partial assignments prunes as much
   as the sign test itself: 1.7, 2.3, 2.8, 3.2 times fewer backtracks at
   orders 23 to 26 on structures with many bases, 1.1 to 1.5 in time.
   Sparse structures gain at most 1.2.
 * The 128 patterns replace the library of Li and Ganesh as final filter
   at order 22 and on part of order 24.  Only the first ten have a z3
   proof.

![The two most frequent sign patterns, both on 10 rays, and the share of refutations they cover](img/sign-patterns.svg)

Sparse structures
-----------------

Structures with few bases are few, but each is expensive; they decide
when an order finishes.  Tried on them
([round 6](../notebook/06-number-of-bases.md)):

![Order 23 by number of bases: share of the structures against share of the solving time](img/where-time-goes.svg)

 * The greedy inequality of [bases.md](bases.md) as a constraint: fewer
   solutions, no gain in time.
 * Building the joins base by base with embeddability tests: at least 100
   times slower.
 * More symmetry breaking: nothing left to break.  Numbering the rays in
   many bases first gives 1.3 to 4 times, irregularly.
 * Cube-and-conquer: about 1.6 times above a minute, a loss below 10 s.
 * Splitting on the 8-vertex gadget: slower
   ([round 9](../notebook/09-known-systems-and-gadgets.md)).
