One cell per piece: what Euler's formula can give
=================================================

[write-up](README.md) | [results](../README.md) | [index of ideas](../IDEAS.md)

Notes by Claude, 22 December 2026, on a suggestion to combine the
covering picture with an Euler-formula argument in the style of Fejes
Tóth.  Section 2 is exact; section 4 is numerical only; section 3 is a
hand argument that nobody else has read.  Nothing here changes a bound.
Raw work: `~/ks-results/agents/fejes` (NOTES.txt); programs in
`../experiments/free-pieces/`.

1. The suggestion
-----------------

(That two caps of 45 degrees are the best set without orthogonal pairs is
claimed in a preprint of October 2026:
[literature](literature.md#sets-without-orthogonal-pairs).)

Colour 1 the rays within 45 degrees of a direction u (threshold t = 1/2
in [bases.md](bases.md)).  A base fails for u in the sphere minus
its six caps of radius 45 degrees: eight congruent cusped triangles
(*pieces*), each with three sides that curve inwards and three cusps.  A
Kochen-Specker system with T bases has 8T pieces that cover the sphere.

![The eight cusped triangles outside the six caps of a base, and one of them enlarged](img/cusped-piece.svg)

Give every piece a cell inside it so that the cells tile the sphere.  By
Euler's formula a cell has fewer than six neighbours on average.  So a
bound on the area of a cell with six neighbours bounds the number of
pieces, by a problem about one piece instead of a search over all
positions of ten bases.

A piece has area 0.19057 sr and the sphere 4 pi, so area alone needs 66
pieces (9 bases).  To exclude T bases the average cell must be smaller
than 4 pi / 8T:

| T | pieces | average cell below (sr) | as a part of a piece |
|---|--------|-------------------------|----------------------|
| 10 | 80 | 0.15708 | 82.4% |
| 11 | 88 | 0.14280 | 74.9% |
| 12 | 96 | 0.13090 | 68.7% |
| 13 | 104 | 0.12083 | 63.4% |

Thirteen bases can cover (13 of the bases of Peres), so 13 is the most
any covering argument at this threshold can give.

2. The largest cell with straight sides
---------------------------------------

A polygon with geodesic sides inside a piece is bounded by segments
tangent to the three caps: a chain of tangents round each cap and one
corner in each spike.  Its area follows from the angles (Gauss-Bonnet);
the tangent points were optimised (`poly.py`) and the areas for 3, 6 and
9 sides confirmed by Monte Carlo (`polycheck.py`).

![The largest polygons with 3, 6 and 9 geodesic sides inside a piece](img/polygons-in-piece.svg)

| sides | largest area found (sr) | part of a piece | pieces needed | bases |
|-------|-------------------------|-----------------|---------------|-------|
| 3 | 0.14658 | 76.9% | 85.7 | 10.72 |
| 4 | 0.15324 | 80.4% | 82.0 | 10.25 |
| 5 | 0.16138 | 84.7% | 77.9 | 9.73 |
| 6 | 0.17131 | 89.9% | 73.4 | 9.17 |
| 9 | 0.17979 | 94.3% | 69.9 | 8.74 |
| 12 | 0.18369 | 96.4% | 68.4 | 8.55 |

![Bases needed against the number of sides of a cell: 9.17 at six sides](img/cell-sides.svg)

The hexagon has two tangents per cap, at 30 and 60 degrees along each
side.  With six sides on average the argument gives 74 pieces: at least
10 bases, which is known.  For 11 bases the hexagon would have to be
smaller than 0.15708 sr.  Only triangular cells would do (86 pieces), and
nothing forces a cell to have three neighbours.

3. The cells cannot have straight sides
---------------------------------------

Where one piece alone covers the points along its own side, its cell has
to follow that side, so cells have sides that curve inwards.  Then the
number of neighbours bounds nothing: a cell with three neighbours can be
the whole piece, with a thin crescent from a nearly identical piece
against each side.  What such a cover wastes is in the neighbours (each
crescent uses up a whole piece), so the local problem is about a piece
together with its neighbours, three parameters each.

![A piece on top of three nearly identical pieces, of which only thin crescents show](img/crescents.svg)

Two further remarks.  The classical bound for coverings by convex discs
(area of the disc over the area of its largest hexagon) is proved for
discs that do not cross, as far as I remember; I did not look it up.
These pieces are not convex and cross freely (diameter 60 degrees,
inradius 9.74 degrees).  And the curvature terms cancel: an arc of a
45-degree circle is concave for the cell outside the cap and convex for
the cell inside, so summing Gauss-Bonnet over the cells gives an
identity, as it did for the level sets of the multiplicity.

4. How few free pieces cover the sphere
---------------------------------------

An argument that handles the pieces one at a time holds just as well
when the eight pieces of a base are taken apart.  So it cannot prove more
bases than (pieces needed by free pieces) / 8.

An optimiser (`free2.c`: single-piece moves aimed at uncovered points,
on grids of 20,000 and then 100,000 points) was run for 72 to 92 free
pieces and the result evaluated on 400,000 points (`ev.c`).  The gap is
the enlargement, in degrees, that the worst point still needs.

| free pieces | 72 | 74 | 76 | 78 | 80 | 84 | 86 | 88 | 92 |
|---|---|---|---|---|---|---|---|---|---|
| uncovered | 6.8% | 5.4% | 4.2% | 3.3% | 2.0% | 0.48% | 0.23% | 0.03% | 0 |
| gap (degrees) | 1.06 | 0.93 | 0.84 | 0.72 | 0.58 | 0.32 | 0.26 | 0.12 | -0.02 |

![Uncovered part of the sphere against the number of pieces, for free pieces and for whole bases](img/free-pieces.svg)

For 80 pieces two independent starts gave 2.06% and 1.95%.  Whole bases
do much worse: 10, 11 and 12 bases leave 8.0%, 3.7% and 1.8% and need
about 2.5, 1.75 and 1.24 degrees (the 1.8% is from round 21; the degrees
are older).

![The cover by 92 free pieces, front and back](img/free-cover.svg)

 * 92 free pieces cover the grid (`cover92.txt`), with a margin of 0.02
   degrees where the grid spacing is 0.3 degrees: not a certified cover.
   88 miss by 0.03%.  I read the number needed as 84 to 92.
 * So no argument about single pieces proves 12 bases (96 pieces), and
   13 is out of the question.
 * 80 free pieces did not cover.  "80 free pieces cannot cover" would
   give 11 bases and may be true, with 2% to spare where ten whole bases
   have 8%.  The error of the optimiser is not known to be smaller than
   that.
 * A first run on 4,000 grid points covered with 80 pieces.  That was an
   artefact: the spikes pass between grid points, and on 400,000 points
   the same pieces leave 3.2%.

Of the distance between the area bound (66 pieces) and what whole bases
need (104), about half comes from the shape of one piece (66 to about
88) and half from the eight pieces of a base being rigidly joined.  The
hexagon bound gets from 66 to 74.

5. Units between a piece and a base
-----------------------------------

Which part of a base carries the difference between 88 and 104?  The
same optimiser was run on units made of some of the eight pieces of a
base ([round 13](../notebook/13-units.md)).  Per cent left uncovered at
equal numbers of pieces:

| pieces | 80 | 88 | 96 | 104 |
|--------|----|----|----|-----|
| single pieces | 2.0 | 0.03 | | |
| a piece and its opposite | 1.9 | 0.01 | 0 | 0 |
| bow-ties: two pieces sharing a cusp | 3.3 | 0.9 | 0.006 | |
| whole bases | 8.0 | 3.7 | 1.8 | 0 |

![The four units drawn on the sphere: antipodal pair, bow-tie, ring and tetra](img/units.svg)

![Uncovered part of the sphere against the number of pieces: bow-ties lie between single pieces and whole bases](img/units-cover.svg)

The bow-ties are from [round 14](../notebook/14-hubs-and-covers.md); the
other rows minimised the largest gap instead of the uncovered area and
are probably too high, except the whole bases.

![What 44 bow-ties leave uncovered: joined in 11 bases, and each on its own](img/bow-tie-cover.svg)

Opposite pieces add nothing.  Two pieces that meet tip to tip cost
something, but joining the four bow-ties of a base costs much more.
An earlier version said that bow-ties behave like whole bases; that was
an artefact of the optimiser.  Units of four pieces gave no better covers
than bow-ties, but the optimiser is one to two per cent off on them.

6. What is left
---------------

 * Eleven bases from single pieces would need a local bound worth 81
   pieces, where the true value is 84 to 92 and straight hexagons give
   74.  It must charge a piece for what its neighbours waste, so it is
   about a piece and its five or six neighbours (15 to 18 parameters),
   with about 2% to spare.  That is not clearly easier than the search
   over ten bases (27 parameters, 8% to spare), which was estimated at
   10^16 to 10^24 cases.
 * Twelve and thirteen bases need the rigidity of a base, and
   bow-ties do not carry it.  "44 bow-ties cannot cover" would give 12
   bases, but has at most 0.9% to spare; "48" would give 13, but 48
   bow-ties leave at most 0.006% and may well cover.
 * Not tried: the same statement for the caps.  A direction is missed by
   a base iff it lies in one of its six caps, so a cover is 6T convex
   caps of radius 45 degrees, tangent in sixes, with no point in more
   than T - 1 of them.  The shapes are convex, but the quantity to bound
   is the same.
