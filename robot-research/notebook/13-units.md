Thirteenth round (22 to 23 December): units between a piece and a base
======================================================================

[index](../IDEAS.md) | [previous](12-order-28-timing.md) | [next](14-hubs-and-covers.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

**Changed since:**

 * The numbers for bow-ties are too high: the optimiser minimised the
   largest gap, not the uncovered area.  "Bow-ties behave like whole
   bases" and the reading at the end are wrong; see
   [round 14](14-hubs-and-covers.md).

Follows the cells of round 10 ([writeup/cells.md](../writeup/cells.md)).
Free pieces cover the sphere with 84 to 92 pieces, whole bases need 104
(13 bases).  Question: which part of a base carries that difference?
Raw work in ~/ks-results/agents/fejes/units; programs in
`experiments/free-pieces/` (`free3.c`, `ev3.c`, `unit.sh`, `split.py`,
`seeded.sh`).  Numerical only; nothing certified.

Units, each a fixed set of the eight pieces of one base, placed freely:

 * antipodal pair: a piece and its opposite (one piece of the projective
   plane);
 * bow-tie: two pieces that meet tip to tip at a cusp;
 * ring: the four pieces round one cap;
 * tetra: four pieces of which no two share a cusp.

![The four units drawn on the sphere: antipodal pair, bow-tie, ring and tetra](../writeup/img/units.svg)

Same optimiser as before (20,000 grid points, then 100,000 for pieces and
bow-ties and 50,000 for the others, evaluation on 400,000).  Per cent of
the sphere left uncovered, at equal numbers of pieces:

| pieces | 80 | 88 | 96 | 100 | 104 |
|--------|----|----|----|-----|-----|
| single pieces | 2.0 | 0.03 | (92: 0) | | |
| antipodal pairs | 1.9 | 0.01 | 0 | | 0 |
| bow-ties | 7.4 | 3.9 | 1.0 | 0.07 | 0.02 |
| rings | 12.8 | 10.3 | 5.0 | 3.2 | 1.1 |
| tetras | 12.0 | 8.3 | 5.5 | 2.0 | 2.1 |
| whole bases, these runs | | | 4.4 | | 0.01 |
| whole bases, round 6 | 8.0 | 3.7 | 2.8 | | 0 (exact) |

![Uncovered part of the sphere against the number of pieces: the bow-ties of this round and of round 14](../writeup/img/units-cover.svg)

 * Antipodal pairs cover with 96 pieces with a margin of 0.2 to 0.3
   degrees (two runs) and with 104 with 0.5 degrees; the grid spacing is
   0.3 degrees.  Pairing opposite pieces costs nothing.
 * Bow-ties behave like whole bases: 7.4, 3.9, 1.0% against 8.0, 3.7,
   2.8%.  A run from a random start and a run seeded with the 13-base
   cover minus four bow-ties both end at 1.0% for 48 bow-ties.  The
   seeded run with 50 leaves 0.07%, 52 from a random start 0.02%.
 * Rings and tetras come out worse than whole bases, which cannot be
   true: two rings, or two tetras, make a base (`split.py`; the split of
   the 13-base cover evaluates exactly like the cover).  The optimiser is
   off by one to two per cent on these units, as it is on whole bases
   (4.4% for 12 against 2.8% found in round 6).  Seeded runs with one or
   two units removed did no better (rings 3.2 and 5.5%, tetras 2.0 and
   5.5% for 100 and 96 pieces).  No conclusion beyond "not better than
   bow-ties".
 * Control: 13 whole bases from a random start reach 0.01%.

Reading: the rigidity of a base is already in two pieces that share a
cusp.  Opposite pieces and, as far as the runs show, further pieces add
little.  A free piece has its thin tips covered by the body of another
piece; in a bow-tie two tips cover each other's end and both are wasted.

So "48 bow-ties cannot cover the sphere" would give 13 bases, "44" would
give 12 and "40" would give 11, with about the same room as the
statements about whole bases (1.0, 3.9, 7.4% against 2.8, 3.7, 8.0%).
A bow-tie has three parameters and reaches 60 degrees from its cusp.
Whether that makes a local argument possible was not looked at.
