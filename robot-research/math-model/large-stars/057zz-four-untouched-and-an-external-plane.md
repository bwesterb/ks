# Four untouched bases leave fourteen rays off a second plane

**Theorem, by hand from earlier bounds.** In a finite uncolourable
family of distinct real rays in dimension three, suppose exactly
four geometric bases avoid Y⊥. Take any other direction X
absent from the family. Then **at least fourteen rays other
than Y lie outside X⊥ ∪ Y⊥**. There is no order restriction.

For perpendicular X,Y, [047f](../interior/047f-fourteen-interiors.md)
gives at least fifteen interiors in their frame, since otherwise
a subset containing X would be forced. Suppose X,Y are
nonorthogonal. Adjoin Y if needed. This cannot add a basis
avoiding Y⊥. Keep X absent. Use all geometric constraints.

## 1. Costs on the horizontal lines

Take Y vertical, and represent each active ray by its slope p,
meaning the ray of (p,1). Active rays exclude Y and all its
perpendiculars, the horizontals. Two slopes represent
perpendicular rays just when their dot product is −1.
Write b for the slope of X. Let F be the set counted in
the theorem, and f its size. The remaining active rays,
called leaves, have slopes on the affine line

    b·p = −1.

In particular each line of slopes through the origin contains
at most one leaf.

By [024d](../single-centre/024d-five-untouched.md) the four
untouched triples are the quarter-turn orbit

    E, RE, R²E, R³E

about Y. These twelve distinct active rays are called the
anchors. Let a be the number of anchors that are leaves.
Then a ≤ 4 since a second leaf in a triple would require
the absent X as completion.

The six lines from the origin to the anchor slopes occur in
three perpendicular pairs. Their six horizontal normals are
present. Apart from the four triples and bases through Y, each
basis is a side consisting of a horizontal and a binary pair
of slopes p,−p/|p|² on the line perpendicular to that horizontal.
Each active ray is in at most one binary pair.

Let g count further pairs of perpendicular horizontals **both**
of whose members have sides. When attempting Y zero the
unpaired horizontals can all be selected. In any further pair
with at most one member having sides, select that member if
present. These choices hit their sides and cannot block any
anchor or any option on the 6+2g lines still under consideration.

On these lines the number of non-anchor options is at most

    (f−12+a) + (6+2g−a) = f−6+2g.                              (1)

The first term counts all non-anchors in F. The second comes
from at most one leaf per line, allowing for the a leaves
already among the anchors.

Suppose f ≤ 13. For g = 0 the budget in (1) is at most seven,
below the twelve non-anchor options required by
[024c](../single-centre/024c-conway-kochen-rigidity.md).
For g = 1 it is at most nine, excluded in 024d. These uses
are of the binary pair arguments there. After the horizontal
choices above, their costs count precisely non-anchor options
on the remaining lines, with no charge for the discarded
horizontals. All unused rays can receive zero.

Each of the 2g further lines carries at least one pair, using
at least one member of F since two leaves cannot span Y.
The further lines have no anchors. Consequently

    4 ≤ 2g ≤ f−12+a ≤ 1+a.

Thus g = 2 and a is three or four. The four further lines
use at least four distinct non-anchors in F. Across **all**
lines at least five binary pairs are required, by
[027c](../zero-arcs/027c-nine-required.md) with Y selected
and the four untouched triples.

## 2. A plane through three anchors

Every anchor slope p satisfies |p| ≥ 1. Otherwise select Y
and the four rotated copies of p. In each binary pair select
the shorter slope, breaking ties arbitrarily. This agrees
with the four previous selections wherever they occur in
pairs. Any perpendicularity among selected active rays would
require two opposite unit slopes, themselves a binary pair,
which is impossible.

We show that three anchors on the affine line force **|b| < 1**.
We also locate any anchor of length one. By shifting the
start of the orbit, take the three leaves in E, RE, R²E.
The three slope vectors of E have pairwise dot product −1.

### A repeated index

The same member of E cannot supply the first and third leaves,
since opposite slopes cannot both have dot product −1 with b.
If two indices agree, choose the sense of the quarter-turn so
they are the first two. Write the slopes of E as

    p = (r,0),    q = (−1/r,u),    w = (−1/r,v),    r > 0,

taking p, Rp and −q as the leaves. Use R(x,y) = (−y,x).
The line has equation x+y = r. Thus, with t = r²,

    b = (−1/r,−1/r),      u = 1/r−r,      uv = −1−1/t,
    |q|² = t−2+2/t.

We have t ≥ 1 and t = 1 is impossible since u is nonzero.
The bound |q|² ≥ 1 now gives t ≥ 2. At t = 2 we would
have b = q, contradicting absence of X. Hence t > 2,
|b| < 1, and only the w orbit can have length one. Also

    rv = (t+1)/(t−1) > 1.                                     (2)

### Three distinct indices

Use the same coordinates for E, now with q, Rp and −w as
the leaves. Their collinearity gives u−v = 2r. Write
u = r+c, v = −r+c. Then

    c² = t−1−1/t,       b = (−c,−1/r),      |b|² = t−1,
    min(|q|²,|w|²) = 2t−1−2√(t²−t−1).

The last expression is at least one, so √(t²−t−1) ≤ t−1
and t ≤ 2. At t = 2 one has b = w or b = −q, both anchors.
Thus t < 2, |b| < 1 and all anchor lengths exceed one.

## 3. Selecting Y

On a line of unit direction d, a leaf must have slope
−d/(b·d). Its binary partner therefore has slope

    z = (b·d)d.

In particular |z| < 1, so it cannot be an anchor. A binary
pair consisting of two anchors requires opposite unit slopes,
called an intrinsic pair. Each anchor line contains just its
two opposite anchor slopes. Thus **every nonintrinsic pair
uses a non-anchor in F**.

If a = 3, at most four non-anchors are in F. All four are
needed on the further lines, one in each pair there. Hence
each of these four pairs has a leaf, and every remaining pair
is intrinsic. By the five-pair requirement there must be an
intrinsic pair. Section 2 gives the repeated-index case and
|w| = 1. Select the four anchors

    w, Rw, −p, −Rp.

These are in F and meet all four triples and both intrinsic
pairs. They are mutually compatible by (2). In each further
pair select z as above. These slopes of length less than one
are mutually compatible and cannot conflict with w or Rw.
For either u′ = −p or −Rp we have

    u′·z ≥ (u′·b − |u′||b|)/2 = (1−√2)/2 > −1.

The inequality follows by writing 2z−b as a reflection of b.
This gives a colouring.

If a = 4, some index repeats and the first case of §2 applies.
The fourth leaf must be −Rw. Indeed −Rp is impossible and
−Rq on the line x+y = r would require u = r−1/r, contradicting
u = 1/r−r. Thus v = r−1/r, and uv = −1−1/t gives t = 3.
Here |q|² = |w|² = 5/3 so there is no intrinsic pair.

There are at most five non-anchors in F, and at least five
binary pairs. Each pair therefore uses exactly one non-anchor
in F. At least four pairs, on the four further lines, have
a leaf. Select z in every pair with a leaf. At most one
other pair remains, and it has an anchor in F. Select that
anchor.

To finish, take an arbitrary anchor in F for each untouched
triple still requiring one. Here are the slopes in F in the
four triples, multiplied by √3.

| Triple | First | Second |
|:---|:---|:---|
| E | (−1,−2) | (−1,2) |
| RE | (2,−1) | (−2,−1) |
| R²E | (−3,0) | (1,−2) |
| R³E | (0,−3) | (−2,1) |

Two entries in different rows never have dot product −3.
Every corresponding unscaled slope u′ has u′·b ≥ −1/3 and
|u′||b| ≤ √2. Thus once more

    u′·z ≥ (−1/3−√2)/2 > −1.

This colours the last case, proving f ≥ 14.
