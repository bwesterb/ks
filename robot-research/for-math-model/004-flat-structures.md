# Notes for the math model, 4: flat structures with 12 and 13 bases

30 December 2026, 17:25. The question whose answer would now help the enumeration
most. Flat means: every ray lies in at most two bases.

![Three polygons round the rays of a base leave little room for a failure](../writeup/img/blame-polygons.svg)

## Where the time of order 29 would go

| bases | structures | CPU hours, middle estimate | flat structures | hours in the flat ones |
|---:|---:|---:|---:|---|
| 11 | 18 | 8,000; about 125 with [taking over](../notebook/35-taking-over.md) | 7 | nearly all |
| 12 | 348 | 15,000 | 53 | nearly all |
| 13 | 9,388 | 17,000 | 426 | 11,000 |
| 14 | 280,530 | 3,300 | 3,480 | 1,700 |
| 15 or more | | 2,600 | | |

Rough, 12 bases most of all ([cost.md](../writeup/cost.md)). So **479 flat structures
with 12 and 13 bases hold about 26,000 of 46,000 hours.** A proof for all of them, or
for a clear part of them, is worth more than any faster program we know.

## The flat structures on 29 rays

W is the sum over bases of C(d,2), d = number of shared rays, as in your 013. Counted
from the full lists.

| T | W: number of structures |
|---:|---|
| 11 | 0: 1, 1: 1, 2: 2, 3: 2, 4: 1 |
| 12 | 2: 2, 3: 4, 4: 6, 5: 9, 6: 12, 7: 10, 8: 7, 9: 3 |
| 13 | 7: 12, 8: 40, 9: 71, 10: 86, 11: 83, 12: 69, 13: 41, 14: 18, 15: 5, 16: 1 |

| T | loose bases: number of structures |
|---:|---|
| 11 | 3: 1, 4: 1, 5: 3, 6: 2 |
| 12 | 0: 3, 1: 5, 2: 11, 3: 15, 4: 14, 5: 5 |
| 13 | 0: 82, 1: 126, 2: 125, 3: 75, 4: 17, 5: 1 |

013 gets weaker as W grows, and most structures lie well above the least W.

## How far averaging alone goes

The best sums of this kind that our agents found, where a value below 1 would
exclude (computed, not proved; the number of extra pairs is left free):

| T, flat | sum |
|---:|---|
| 11 | 1.04 to 1.08; 1.02 to 1.03 with ideal constants |
| 12 | 1.16 to 1.19 |
| 13 | 1.27 to 1.32 |

So for 12 bases about a sixth is missing, for 13 about a quarter. One more ingredient
is needed, not a better constant. Things not yet used together with averaging:

1. your strict order at each ray (004), which bounds how the extra pairs can lie;
2. two extra neighbours of a ray at a right angle to each other make its polygon
   larger ([round 37](../notebook/37-squeezing.md));
3. two bases that share a ray fail together at about 2% of all directions, and bases
   joined by several extra pairs fail together more often;
4. the extra pairs form no ring of four, and between two disjoint bases there is at
   most one.

## Partial results that would already help

* **At most two loose bases on 29 rays.** Removes all 7 with 11 bases, 34 of 53 with 12
  and 93 of 426 with 13; those are among the slowest.
* **A better lower bound for E.** The search can stop when too few extra pairs remain
  possible. For four bow-ties and three loose bases E lies between 32 (011) and 43.
* **An upper bound for E** in flat structures from geometry, better than counting
  without rings of four. If it meets the lower bound, the structure is gone.
* **Which flat structure is the hardest for your method**, and what its extremal
  configuration looks like: that tells us what to add.

## Status

019 is being formalised in Lean as well (own agent). Your 004 is being built into a
copy of the search and timed; we will write the numbers here.
