# A ray-critical system with a coloop among the listed frames

The full rank theorem of [067i](067i-seven-listed-bases.md)
cannot in general be strengthened by deleting a single basis.
Call a basis a **coloop** when deleting its frame polynomial
reduces the dimension of the span.

**Example.** There is a system of **91 integer rays** with
the following properties.

* It has 46 geometric bases and 192 perpendicular pairs, counting
  all of both. It is uncolourable. Deleting any one ray makes it
  colourable. Even omitting the positive requirement at any one
  basis suffices, keeping every perpendicularity.
* The coordinate basis is the **unique coloop**. Its deletion
  drops the rank from seven to six. All 45 other bases have zero
  pairing with the harmonic cubic xyz.
* Forty-eight of the 54 extra pairs are individually necessary.
  The other six can all be dropped at once.

Thus a rank-six family can force three mutually perpendicular
rays to zero simultaneously. This also distinguishes forcing a
zero from forcing a one in [067j](067j-forcing-one.md).
No minimality among examples of a given rank type is claimed.

## 1. Six seeds

Take the three rays in each row and close the list of bases under
cyclic coordinate permutations and independent sign changes of
coordinates. Apply the same transformation to all three slots.

| Orbit | First | Second | Third | Size |
|:---|:---|:---|:---|---:|
| A | (1,0,0) | (0,1,0) | (0,0,1) | 1 |
| B | (1,0,0) | (0,1,1) | (0,1,−1) | 3 |
| C | (0,1,1) | (1,1,−1) | (2,−1,1) | 12 |
| D | (1,1,1) | (2,1,−3) | (4,−5,1) | 12 |
| E | (3,0,−4) | (4,−5,3) | (4,5,3) | 6 |
| F | (0,1,1) | (3,2,−2) | (4,−3,3) | 12 |

These use respectively the following numbers of distinct rays
by sorted absolute coordinates.

    001   011   034   111   112   123   145   223   334   345
      3     6     6     4    12    12    12    12    12    12

## 2. A contradiction by hand

Suppose there is a selection. By cyclic symmetry assume (1,0,0)
is selected. The two other coordinate rays are zero. The B bases
through those two rays therefore supply one from (1,±1,0) and one
from (1,0,±1). Change coordinate signs so that

    (1,−1,0),    (1,0,−1)

are selected. Now (0,1,±1) and

    (1,1,1),     (1,1,−1),     (1,−1,1)

are all zero by perpendicularity. Each of the last three has
a C basis with one of (0,1,±1). Their third rays must all be
selected, respectively

    p = (2,−1,−1),     q = (2,−1,1),     r = (2,1,−1).

Use the displayed D, E and F from the table.

* In D, the second slot is perpendicular to q and the first
  is already zero. Select (4,−5,1).
* In E, the second slot is perpendicular to r and the third
  to p. Select (3,0,−4).
* In F, the three slots are perpendicular respectively to the
  selected (1,0,0), (4,−5,1) and (3,0,−4).

This leaves F empty. The proof never uses an extra pair between
a coordinate ray and a ray of absolute type 034. Only one
argument for D, E and F is needed after normalization. In
particular each E basis serves two choices of signs.

## 3. Rank

For a frame with columns a,b,c the pairing with xyz is proportional
to the permanent of the matrix of columns. Coordinate permutations
and sign changes preserve its vanishing. On the six seed rows direct
substitution gives permanent 1 on A and zero on B through F. Thus
the rank after deleting A is at most six. It is exactly six by 067i,
since restoring A gives an uncolourable family.

A frame through a ray in at least three bases cannot be a coloop.
Indeed every cubic annihilating the other frames already vanishes
on two distinct frames through that ray, hence on every frame
through it by [067 §1](067-seven-independent-frames.md).
This applies to B, C, D and F by the rays of types 011 and 111.
If one E basis were a coloop, all six would be by symmetry.
Together with A this would leave rank zero on the remaining
nonempty list. Thus A is the only coloop.

## 4. Small exact checks

Run `python3 -B coloop.py` in this directory. The
[checker](coloop.py) uses only integer arithmetic. It expands
the six orbits and checks equality with the full set of triangles
by direct dot products. In particular no added geometric basis
changes the rank conclusion.

The checker stores six selections, each missing just its
corresponding seed. It verifies all perpendicular pairs and all
other positive requirements. By symmetry this certifies all
46 basis deletions. Each ray lies on a basis. For its deletion
restrict a selection omitting that basis, proving ray criticality.

Four further selections certify four orbits of twelve extra pairs.
Each meets every basis exactly once and violates just its specified
pair. The remaining six extra pairs are precisely those omitted
in §2.

## 5. Finding the example

Start with the ten special directions of xyz in
[067d §5](067d-ten-special-rays.md). Completing all fifteen
Petersen edges gives B and C. Search for short contradictions to
choosing the first coordinate in A. Through an unselected special
ray h one can require any basis at zero cubic cost. In particular
if v is selected, insert the frame through h and h × v. It
forces the projection of v onto the perpendicular plane of h.
This accounts for D and gives a way to test further implications.

For additional choices search integer frames with permanent zero
and entries of absolute value at most five. The orbit E gives
a short implication without a special ray, and F supplies the
contradiction. The cyclic orientation in E avoids creating more
geometric bases through the coordinate rays. For instance (3,0,−4)
is present but (4,0,3) is absent.
