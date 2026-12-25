Fourteenth round (25 December): hubs, sparse structures again, bow-ties
=======================================================================

[index](../IDEAS.md) | [previous](13-units.md) | [next](15-flat-systems.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Drawing figures for the write-up suggested three questions (sections 2
to 4).  A fourth thread looked for unusual ways to draw the data (section
1).  One subagent each.  Raw work in `~/ks-results/agents/`: `insight`,
`flat28`, `surplus`, `bowseed`, each with a NOTES.txt.  "Checked" below
means recomputed in the main session with separate code.  Nothing is
certified, and the bound stays at 28.

1. Real systems have a hub
--------------------------

A *hub base* is a base whose three rays lie in at least 4, 3 and 2 bases.

| graphs | with a hub base |
|--------|-----------------|
| real critical sets up to 35 rays, Conway-Kochen and Peres included | 60 of 60 |
| real critical sets on 36 to 46 rays | 20,498 of 21,093 |
| candidates of orders 25 to 27 | 0 of 1622 |

![Largest number of bases through one ray against the number of rays, for real critical sets and candidates; those without a hub base are marked](../writeup/img/hubs.svg)

 * The real sets were cut, in random order, from about 2050 larger ones.
   The 60 small ones are not independent, and many are probably relatives
   of Conway-Kochen.  Other orders of removal gave a hub base in 138 of
   138 sets with at most 45 rays.
 * It is not a law: real sets without a hub base exist from 36 rays on.
   A SAT search for one with at most 35 rays inside 123 random closures
   found none; 14 of these timed out.
 * Checked: Conway-Kochen and Peres have a hub base, and none of the
   stored candidates has.

**Search of the structures with a hub base.**  A hub base is witnessed by
at most 7 bases (itself and 3 + 2 + 1 others).  From 8 bases on, one can
therefore be deleted without destroying it.  If the canonical deletion
prefers such a base, the generator may drop every structure with 7 or
more bases and no hub base.  The program is a patch on the new solver,
`experiments/hub-base/kbhc.diff` (run with `HBG=1`).

| order | structures with a hub base | CPU time | candidates |
|-------|---------------------------|----------|------------|
| 25 | 121,054 | 12 s | 0 |
| 26 | 752,049 | 114 s | 0 |
| 27 | 5,219,525 | 0.36 h | 0 |
| 28 | 39,635,748 | 4.7 h | 0 |

 * So no system on 28 rays has a hub base, if the program is right.  The
   counts at orders 21 to 25 agree with those of a generator without this
   pruning.  The patch was read in the main session; it has not had an
   independent review.
 * For the lower bound this only splits the work, and the part that is
   left is the expensive one.  It is a cheap place to look for a smaller
   system: about 60 CPU-hours for 29 rays and 800 for 30, extrapolated.

Also seen: candidates are of two kinds.  Most have 16 bases or more, with
nearly every ray in exactly two; the others have 14 or fewer and need 14
to 25 further pairs.  Real systems are like the second kind.  And Peres
can be turned so that it shares 17 rays with Conway-Kochen (checked);
the union of 47 rays contains no uncolourable set of 30 or fewer.

2. Order 28: the structures that the sample missed
--------------------------------------------------

In [round 12](12-order-28-timing.md) the slow structures are those in
which no ray lies in many bases.  794 of the 27,473 structures with 13
bases have every ray in at most two bases, and the sample of 80 contained
none of them.  Twenty random ones were run, limit 30 minutes:
17 hit the limit, the others took 306, 448 and 785 s.

| most bases through a ray | structures | sampled | stopped | CPU-hours, lower bound |
|---|---|---|---|---|
| 2 | 794 | 20 | 17 | 342 |
| 3 | 13,507 | 38 | 3 | 941 |
| 4 | 9,162 | 29 | 0 | 27 |
| 5 or more | 4,010 | 13 | 0 | 0.3 |
| all with 13 bases | 27,473 | 100 | 20 | 1310 (775 to 1960) |

![The estimated 2400 hours of order 28 by number of bases](../writeup/img/order-28.svg)

 * It was 940, so order 28 now takes at least about 2400 CPU-hours
   instead of 2000.  The interval covers sampling only; what the stopped
   structures would have taken is unknown.
 * The runs printed 37 candidates, all refuted by the sign test (checked
   by running it again).  The search of order 28 was not started.
 * Neither the components, nor the cycles, nor the size of the symmetry
   group predicts which of them finish.  Three are too few to tell.

3. Surplus of orthogonal pairs
------------------------------

Conway-Kochen has 71 pairs, 12 more than 2n - 3; Peres has 9 more, the
candidates 2 to 8.  Does the surplus lead to small systems?  **No.**

 * Colourable sets do better: the highest surplus found on 31 rays is 19.
   Of the open symmetric candidates on 30 rays, 36 of 53 have surplus 9,
   like Peres.
 * What does work is lowering the *number of colourings*, one ray at a
   time (`experiments/colourings-walk/gs2.cpp`).  From random starts it
   finds Conway-Kochen without being given any of its rays.  Hits in
   equal time (240 CPU-seconds):

| guide | hits on 31 rays |
|-------|------|
| colourings only | 17 |
| colourings, and surplus up to 8 | 37 and 41 (two weightings) |
| colourings, and surplus without a cap | 0 (in 160 s) |
| surplus only | 0 |

 * On 28, 29 and 30 rays: nothing in 12,877 runs (12.7 billion moves).
   The best set of 30 rays has exactly one colouring and shares 29 rays
   with Conway-Kochen (checked: there are four such sets with coordinates
   up to 2).
 * Weak evidence.  The walk mostly falls back on Conway-Kochen, and on 33
   rays it did not find Peres.  Something like Peres on 30 rays could
   have been missed too.

4. Bow-ties cover better than round 13 said
-------------------------------------------

Four bow-ties make a base, so the best cover by 44 bow-ties is at least
as good as the one by 11 bases; round 13 had 3.9 against 3.7%.  The cause:
`free3.c` minimises the largest gap and not the uncovered area.  A new
optimiser for the area (`experiments/free-pieces/area.c`) gives, on a
grid finer than the one it was fitted on:

| pieces | 80 | 88 | 92 | 94 | 96 |
|--------|----|----|----|----|----|
| bow-ties | 40 | 44 | 46 | 47 | 48 |
| uncovered, round 13 | 7.4 | 3.9 | | | 1.0 |
| uncovered, now | 3.34 | 0.88 | 0.43 | 0.06 | 0.006 |
| whole bases, same optimiser | 7.98 | 3.91 | | | 1.81 |

![What 44 bow-ties leave uncovered: joined in 11 bases, and each on its own](../writeup/img/bow-tie-cover.svg)

 * Checked on two million random points: 0.88% for 44 and 0.006% for 48.
   The covers are `bow44.txt` and `bow48.txt`.
 * For 44, six of seven random starts end between 0.88 and 1.07%.  For 40
   they do not agree, so the true value may be clearly lower.
 * In the best cover by 44 no four bow-ties are close to forming a base.
 * "48 bow-ties cannot cover", which would give 13 bases, has almost no
   room and may be false.  "44 cannot cover", for 12 bases, has at most
   0.9%.  Bow-ties do not behave like whole bases: joining them costs a
   lot.
 * The other rows of the table of round 13 used the old objective and are
   probably too high as well; they were not redone.

What is left
------------

 * The hub-base search on 29 rays, after a review of the patch.
 * A walk that finds Peres by itself, and then 28 to 30 rays with the
   neighbourhood of Conway-Kochen excluded.
