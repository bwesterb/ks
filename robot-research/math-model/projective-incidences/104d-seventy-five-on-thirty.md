# At most 75 perpendicular pairs on 30 real rays

**Theorem by hand.** For n ≥ 4 distinct real rays in dimension
three let m count the perpendicular pairs. Then

    336m ≤ 11n² + 529n − 250.

At orders 26 through 31 this gives **62, 65, 69, 72, 75, 79** respectively.
At minimum degree three the stronger conclusion holds with
the following term added on the left, where dₓ is the degree of x,

    Σₓ (11(dₓ−5)(dₓ−6) − 10[dₓ=4] − 20[dₓ=3]).

The new step after [104b](104b-triangles-and-quadrilaterals.md)
and [104c](104c-seventy-two-by-pentagons.md) is to count the
**changes between ordinary and heavy neighbours** in the cyclic
order at each heavy vertex. The resulting bound is sensitive to
quadrilaterals with one heavy corner. We account for these and
all-ordinary quadrilaterals separately.

## 1. Two counts of the quadrilaterals

Use the arrangement hypotheses and notation of 104b and 104c.
Each projective line contains at least two heavy vertices.
Write O for an ordinary vertex and H for a heavy one.
There are t ordinary vertices and h heavy vertices, with
tᵢ counting vertices of multiplicity i and D = Σ_{i≥3} i tᵢ.
We will prove

    11t ≥ 125 + 29D − 105h − 5t₄ − 10t₃.                        (1)

Let A count all-O quadrilaterals and R all other quadrilaterals.
Write R₁ for the ones with exactly one H. Let f count all
nontriangles, S count their H corners, and J = Σ_{j≥6}(j−5)
over faces of size j ≥ 6. The excess P of all face sizes above
three and the quantity Δ from 104b satisfy

    P = t−3−D+3h = 2f−A−R+J,         Δ = 2t−4D+14h−14.

The strip argument of 104c §1 immediately gives

    3A + R ≤ 2Δ − P.                                             (2)

Indeed, for each nontriangle g let t_g and s_g count its OO
edges bordering a triangle and another nontriangle respectively.
Write h_g for its number of H corners. In 2Δ−P the nontriangle
contribution from 104b (3) is 7j−25+2h_g−2t_g. This gives
3−2t_g for each all-O quadrilateral. Elsewhere it gives at
least 2s_g, with at least one unit to spare on a quadrilateral,
by t_g+s_g ≤ j−h_g and, for mixed quadrilaterals, t_g+s_g ≤ 3−h_g.
Strips through all-O quadrilaterals starting at triangles use
distinct s_g at the other nontriangles. The monochrome triangle
contribution is nonnegative.

The second count will give

    4t − 5P − C ≤ A + (2/5)R,        C = 2D−4h+t₄+2t₃.           (3)

Multiplying by five and using (2) gives
20t−23P−5C ≤ 4Δ, precisely (1).

## 2. Paying for the all-O quadrilaterals

At each ordinary vertex o define

    b(o) = 2 − # incident OOO or OOH triangles.

This is nonnegative. Every triangle counted uses at least one
edge from o to an O neighbour, and no such edge borders two
triangles by 104b. With at most two O neighbours this suffices.
With three O neighbours only two sectors touch H, so three
counted triangles would use at least four O edges. With four
O neighbours each counted triangle uses two.

Call a corner of an all-O quadrilateral eligible if both edges
there border nontriangles on their other sides. Such a corner
and the sectors immediately to its left and right are all
nontriangular. We claim one can allocate a total of 1 per
all-O quadrilateral among its eligible corners, with each
corner receiving at most 1, and with total a(o) at o satisfying

    a(o) ≤ b(o),                    Σₒ a(o) = A.                  (4)

Use the marks from 104b §2. For every edge bordering a triangle
mark the edge opposite it in the quadrilateral. No edge can
carry two marks. Moreover an all-O quadrilateral cannot have
two **opposite** edges marked by its neighbours. That would
give a strip with both ends triangular, forbidden in 104c §1.

* With two triangle neighbours the two edges to them are
  adjacent. Assign 1 at the unique eligible corner, where
  the two marked edges meet.
* With one triangle neighbour assign 1/2 at each end of the
  marked edge. These are the two eligible corners.

These assignments use half a unit per end of each marked
edge. At a vertex with four nontriangle sectors they sum to
at most 2, by uniqueness of the marks. If an eligible corner
has a triangle in its opposite sector, it is the only eligible
corner there, and b(o) ≥ 1.

Consider now a quadrilateral Q with no triangle neighbours.
If it shares an edge with a quadrilateral with two triangle
neighbours, choose such an edge. Assign 1 to Q at the end
next to a triangle of the neighbouring quadrilateral. Here
Q has the only eligible corner.

For each remaining Q we can assign 1/2 at two corners. To see
this, allow 1/2 at every corner of every remaining Q, with
the following exception. The only possible excess occurs
at a vertex with four nontriangle sectors, when a quadrilateral
with two triangle neighbours sits **opposite** Q. In that case
neither adjacent sector can be another remaining quadrilateral,
and the two adjacent sectors can each have received at most
1/2. If both have received 1/2, each must have marked its edge
shared with Q, since the opposite quadrilateral already marked
its own two edges here. Disallow the assignment to Q at this
corner. At most one corner per Q is disallowed, since two such
corners would give Q two opposite edges marked by neighbours.
Choosing any two allowed corners per remaining Q proves (4).

## 3. Changing neighbour type at a heavy vertex

At a heavy vertex v of multiplicity i read the circular list
of the 2i neighbouring vertices, one on each incident edge.
Write 2r for the number of changes between H and O, and u
for the number of O entries flanked by H on both sides.
Call these u entries singletons. Write I for the number of
sectors OO whose two adjacent sectors are also OO.
With cᵢ = 2i−4+[i=4]+2[i=3] we claim

    2r + (3/5)I ≤ cᵢ + u.                                        (5)

For a constant list this follows from 6i/5 ≤ cᵢ. Otherwise
there are r runs of O, with u of length one. Thus 3r ≤ 2i+u.
In particular 2r ≤ cᵢ+u. Indeed for r ≥ 4 use 3r ≤ 2i+u
directly, for r ≤ 2 use cᵢ ≥ 4, and for r = 3 use cᵢ ≥ 6
unless i = 3 or 4, when u ≥ 9−2i suffices.

If I > 0, each O run of length l contributes (l−3)₊ and at
least one run has length at least four. Thus I ≤ 2i−3r+u−1.
To prove (5) it suffices that

    5cᵢ−6i+2u−r+3 ≥ 0.

For i ≥ 6 or i = 3,4 use r ≤ i. At i = 5 this is
3+2u−r ≥ 0, by u ≥ 3r−10 when r ≥ 4.

Each change of neighbour type at v uses a sector that is
either an OHH triangle or a nontriangle. Call a singleton
clean if both its changes use triangles. Every other singleton
consumes at least one nontriangular change, and these changes
are distinct since a change involves only one O entry.

Each quadrilateral counted by R₁ occurs as an OO sector at
its unique H corner v. If it is not counted by I, choose
one adjacent sector which is a change. Again these changes
are distinct, and none is used by a singleton, because their
O entries are adjacent to another O. If such a chosen change
is triangular, record the incidence at its O entry.

Let K(o) count the clean singletons at o, summed over its
H neighbours. Let L(o) count the recorded incidences at o.
Let Y count all OHH triangles. Summing (5) now gives

    2Y + (3/5)R₁ ≤ C + Σₒ (K(o)+L(o)).                           (6)

Indeed each OHH triangle contributes two triangular changes.
The nontriangular changes already pay for all singletons
except the clean ones and for the chosen nontriangular changes
at R₁. Each recorded incidence can cover the needed 3/5
by contributing a full unit.

## 4. Checking the ordinary end of a change

A clean singleton at o is a pair of OHH triangles meeting
along a radial edge from o to H. Each recorded incidence
is an OHH triangle and a one-H quadrilateral meeting along
such an edge. In particular

    K(o) + L(o) + 2a(o) ≤ 2b(o).                                  (7)

Check the four radial neighbours at o.

* With fewer than two H, or with exactly two opposite H,
  there is no OHH triangle. Use (4).
* With exactly two adjacent H, K(o) = 0 and L(o) ≤ 2. If
  L(o) > 0, the sole HH sector is triangular and at least
  one of the two HO sectors is nontriangular. At most one
  OOO or OOH triangle is possible, since an OOO triangle
  would use both edges to O neighbours. Hence b(o) ≥ 1.
  If a(o) > 0 as well, the sole OO sector and both HO sectors
  are nontriangular, giving b(o) = 2 and a(o) ≤ 1.
* With three H, a(o) = 0 and K(o) ≤ 1. Of the two HO sectors
  at least one is nontriangular by the OO edge rule. Thus
  b(o) ≥ 1, and L(o) ≤ b(o) since each record uses a
  nontriangular HO sector.
* With four H, a(o) = L(o) = 0 and K(o) ≤ 4 = 2b(o).

Put B = Σₒ b(o). By (4), (6) and (7),

    2Y + (3/5)R₁ ≤ C + 2B − 2A.

Also B−Y is 2t minus the total number of ordinary triangle
corners. There are 4t ordinary corners in all, so

    B − Y = −2t + P + 3f − S.

Use 2f = P+A+R−J to obtain

    4t−5P−C ≤ A+3R−3J−2S−(3/5)R₁ ≤ A+(2/5)R,

where S ≥ R₁+2(R−R₁). This proves (3), hence (1).

## 5. Returning to the rays

Count pairs of lines in (1). We obtain

    11n(n−1) − 250 ≥ Σ_{i≥3} (11i²+47i−210−10[i=4]−20[i=3]) tᵢ.

All coefficients are positive, starting with 10, 144, 300, 468.
At minimum degree three the polar lines satisfy the arrangement
hypotheses and the n given rays are heavy vertices. Keeping just
these terms and using 11i²+47i−210 = 168i−540+11(i−5)(i−6)
gives the claimed weighted result. The correction at each integer
degree is nonnegative.

For arbitrary families the unweighted result at orders four
to six follows from the path count 4m ≤ n(1+√(4n−3)) of
104b §4. From order seven on delete a vertex of degree at most
two if one exists, using 22n+518 ≥ 672 as the increase of
the right hand side per step.
