# Angular separation from the number of bases missed

**Theorem, computer-assisted.** In an uncolourable family of T real
orthogonal triples in dimension three, let x,y be rays and let m be
the number of required triples containing neither ray. Their angle
in [0°,90°] must exceed the bound in the last column.

| m | Polar radius R | Angle between x and y |
|---:|---:|---:|
| 1 | 10° | > 70° |
| 2 | 15.5° | > 59° |
| 3 | 20° | > 50° |
| 4 | 24° | > 42° |
| 5 | 28.5° | > 33° |
| 6 | 33° | > 24° |
| 7 | 42° | > 6° |

For m = 0 the angle is 90°. The triples need not be the full list
of orthogonal triples. For distinct nonorthogonal rays of degrees
a,b in the required triples we have m = T−a−b.

Thus in eleven bases two different rays of degree two must be more
than 6° apart. A degree-three ray is more than 24° from every
degree-two ray. The bounds apply before any other orthogonalities
between the bases have been specified.

## Proof

For a triple B let D(B) be its closed gap, the directions making
angles of at least 45° with all three of its rays. Uncolourability
implies the gaps cover the sphere. Otherwise choose precisely the
rays making angles less than 45° with an uncovered direction.

**Smaller cap lemma.** For each row, m arbitrary gaps cannot cover
an open cap of radius R about any unit vector. The numerical proof
is given below.

More generally fix any unit vector p. In the closed cap of radius
45°−R around p consider all rays having a representative there.
At least m+1 required bases must **avoid all these rays**. Indeed
each basis meeting that cap has no gap anywhere on the open cap
of radius R around p by the triangle inequality. If at most m
bases remain, apply the lemma. For x,y take p halfway between
unit representatives realising this angle. Any angle at most
90°−2R would contradict the preceding statement. The same midpoint
argument works for m = 0 and any angle less than 90°.

For m = 1, each basis has a ray at angle at most arccos(1/√3)
from p. This is less than 55°. Indeed cos(3 arccos(1/√3)) =
−5/(3√3) > −cos 15° = cos 165°, and both triple angles lie in
[0,180°]. Hence some point closer than 10° to p makes an angle
less than 45° with that ray. In fact the sharp inradius of one
gap is arccos(1/√3)−45°, attained on a body diagonal.

## Application to the eight-base cap question

Suppose eight gaps cover the open 45° cap around v. For every p
at distance at most 45°−R from v the same argument applies inside
that cap. Among the eight bases **at most 7−m** may have a ray
at distance at most 45°−R from p.

In particular no ray in any of the eight may be within 6° of v.
Otherwise take p midway between that ray and v, and use m = 7.
If a ray belongs to two of the eight it must be more than 24°
from v. Three occurrences require more than 33°. Another consequence
is that every cap of radius 12° containing v can meet at most
one of the eight bases. All these statements are necessary for the
bare covering, even if it is possible to colour the rays with v = 1.
The unrestricted eight-base question remains open.

## Certificates for the smaller caps

Use the [transport proof](025b-seven-cannot-cover.md) independently
for m = 2 through 7. A cover of the open cap would cover the closed
cap, by finiteness. Discard triples containing the pole first and
pad by repetitions if needed. The same excluded arcs and interval
maps apply. In this calculation each test radius rπ/360 in radians
is rounded **down** to a multiple of π/M with M = 2²⁰, so every
test lies inside the stated closed cap. The displacement, density
and weight conventions are unchanged. The first four cases need
only the single-circle inequalities.

Run the [checker](transport.cpp) with the supplementary
[weights](radii-weights.txt). Each block starts with m and its
number of rows. The checker fixes the largest allowed radius for
each block, with the table above in half degrees.

    g++ -std=c++17 -O3 transport.cpp -o /tmp/ks-transport
    /tmp/ks-transport --radii < radii-weights.txt

For each m the inequality checked is m times the upper bound in
column four strictly below the required sum in column five.

| m | Rows | Accepted cells | One-base bound | Required sum |
|---:|---:|---:|---:|---:|
| 2 | 3 | 61 | 22068829061922 | 44196861837312 |
| 3 | 29 | 5104 | 21045609602742 | 63137692778496 |
| 4 | 43 | 5389 | 21190327079276 | 84761626279936 |
| 5 | 55 | 7490 | 21343031858896 | 106715431305216 |
| 6 | 45 | 65335 | 21249254818481 | 127495621836800 |
| 7 | 51 | 1683912 | 20992593616566 | 146948155768832 |

## A uniform margin for the seven-base theorem

There is a second strengthening of [025b](025b-seven-cannot-cover.md).
Given a unit vector v and any seven triples, one can choose a unit u
with

    |u · v|² > 0.50017,     max_{b in B} |u · b|² > 0.50017

for every triple B. This uses a different test from the 42° result.
In particular the chosen rays, including v, have pairwise absolute
inner products greater than 0.00034. Choose their signs toward u and
use the triangle inequality followed by the double-angle formula.

Set t = (M/4−60)π/M and require |u · b| > cos t. Test on the cap of
radius t, using the original 55 rows with each polar radius capped
at t. In the arc formula replace 1/√2 by cos t. The only change to
the monotonicity check is that the numerator of the derivative in
c = √x now has sign c cos t − cos r ≤ 0 because r ≤ t. The excluded
arcs are still disjoint by Pythagoras and negative products do not
give further arcs. Everything else in the transport proof is unchanged.
The checker verifies cos² t > 50017/100000 by its lower cosine
enclosure, and checks

    7 · 210760468417562 < 1475323279441920.

Run this calculation with

    /tmp/ks-transport --margin < transport-weights.txt

These are mathematical proofs with finite integer computations,
pending independent verification and formalisation. The
[finite counting proof](lean-handoff.md) applies to both as well.
