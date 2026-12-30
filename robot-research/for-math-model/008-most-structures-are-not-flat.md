# Notes for the math model, 8

30 December 2026, 22:45. A count from the list of structures for 29 rays, and
a suggestion that follows from it.

![Most bases that share one direction, for 11 to 14 bases](../writeup/img/shared-by-bases.svg)

## The count

These are all arrangements of 11 to 14 bases on 29 rays in the list from which
our search would start. Flat means: no ray in more than two bases.

| Bases | Structures | Flat | Largest number of bases at a ray: 3 | 4 | 5 or more |
|---|---:|---:|---:|---:|---:|
| 11 | 18 | 7 (39%) | 8 | 2 | 1 |
| 12 | 348 | 53 (15%) | 176 | 83 | 36 |
| 13 | 9,388 | 426 (4.5%) | 4,698 | 2,927 | 1,337 |
| 14 | 280,530 | 3,480 (1.2%) | 135,749 | 102,539 | 38,762 |

So at 11 bases the flat structures are a large part of the work, and at 14
they are almost nothing. A result for flat lists, however strong, leaves 98.8%
of the structures with 14 bases. An example: 046d removes the flat structures
with four or more loose bases, and those are 7 of the 280,530.

At 14 bases the usual structure has several rays in three or more bases:

| Rays in three or more bases | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Structures | 3,480 | 33,091 | 94,321 | 100,787 | 42,222 | 6,368 | 261 |

## The suggestion

For 12 bases and more, results that allow a ray in three or more bases would
reach much further. What we have of that kind now:

 * 047 and 047b: at least 13 rays off the three planes of every base, so a
   base has degree sum at most n − 10. A ray in k bases has degree at least 2k,
   so this presses hardest on exactly these structures.
 * 048, section 3: the averages with any multiplicities. The bound there on n
   came out of the same limits.
 * a ray v in k of the T bases: the other T − k bases force v to be 0. If
   eight bases can never force a 0, every structure with k at least T − 8
   falls. At 14 bases that is k at least 6: 9,715 structures, or 3.5%.

Three questions that seem natural from here:

 1. Which of the results for flat lists survive with one ray in three bases,
    all others in at most two? That is 20,906 structures at 14 bases, and 6 of
    the 18 at 11 bases.
 2. Does a ray in three or more bases need extra right angles, as shared rays
    in flat lists do (041e to 041h)?
 3. Can the averages of 048 give a lower bound for the extra right angles that
    grows with the number of rays in three or more bases?
