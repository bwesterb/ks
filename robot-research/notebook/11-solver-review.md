Eleventh round (22 to 23 December): review of the new solver, end of order 27
=============================================================================

[index](../IDEAS.md) | [previous](10-near-misses.md) | [next](12-order-28-timing.md)

> Changed since: the old program also finished 0.18580 and 0.18582 on 23
> December, after about 32 and 30 hours, both without candidates.

Lab notes as written at the time; paths are relative to `robot-research/`.

A second agent, told to assume a soundness bug in `kbH.cpp`, `mini.h` and
`trie.h` and to find it (~/ks-results/agents/solver-review, NOTES.txt).
None found, by reading or by test; no proof logs, so evidence only.

 * Faults found, all ending in a crash or an ignored option: clause
   offsets overflow at 2^31 entries (days on one structure, by
   extrapolation); -Q 20 with a library of under 20 graphs reads out of
   bounds; -c and -G without -Q are ignored.  `guards.patch` there makes
   all four stop with a message; applied to the copy in this repository.
 * Order 24 complete: 1,748,733 structures, old and new agree part by part
   without -Q -G; with them 834,992 structures remain, no candidates.
 * Small or no library, orders 16 to 25 and 28: model sets identical to
   CaDiCaL, about 746,000 models.
 * Order 27: all 327 candidate classes of 26 parts found again; all 506
   candidates found when 10 to 30% of the variables are fixed to them.
 * Seven planted bugs all caught.  One in the shared symmetry code shows
   only against the old program, not against `kbH -M 0`.
 * Open: of the 49 structures of order 28 with 10 or 11 bases, 47 take more
   than 6 seconds; hardly any was run to the end.

Order 27 finished on 23 December at 15:37 (state in writeup/README.md).
The new solver against the old on the last structures: 0.18571 1.5 h
against 28 h, 0.18574 3.4 against 28.5, 0.18563 4.6 against 30.5; 0.18582
1.0 and 0.18580 5.6, the old program unfinished after 24 and 27 hours.

![Hours for the last five structures of order 27: 1 to 5.6 with the new solver, 28 to 32 with the old program](../writeup/img/last-structures.svg)
