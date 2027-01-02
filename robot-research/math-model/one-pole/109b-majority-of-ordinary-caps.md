# All colourings by majority of ordinary caps

Use distinct real rays in dimension three. The open cap with
pole p consists of the rays x with |p·x| > 1/√2, using unit
vectors. Both p and x denote lines. Call a set independent if
it contains no perpendicular pair.

**Theorem.** Start with all ordinary 45° caps. Given any three
available regions, take the points belonging to at least two of
them. Repeat as needed. On any finite configuration X the traces
of these regions are **exactly the independent sets**. In
particular, keeping the traces that hit every required basis
gives exactly all 010 colourings.

The poles are free, with no prescribed angles between them.
Every intermediate region avoids perpendicular pairs on the
**whole real projective plane**, including at directions absent
from X. This is the advantage over [alternating latitude
bands](109-every-colouring-from-one-pole.md).

The second result below is a converse test for **one round**.
If a partial colouring contains a negative triple of 1s, it fixes
which two of the three caps have to select **each and every 1**.
For a colouring whose 1s are maximal independent the remaining
tests are three separate problems of fitting a single cap.

## 1. Generation

Write M(A,B,C) for the union of the three pairwise intersections.
Two rays in M must occur together in at least one input. Thus
independence is preserved.

Consider a partial assignment on X with independent 1s. Every
restriction to at most two rays agrees with an ordinary cap.

* For two 1s take the bisector of their acute angle.
* For two 0s take their common perpendicular.
* For a 1 at x and a 0 at y, let δ be their projective distance.
  In their plane turn from x away from y by 45°−δ/2. The two
  distances to the pole are 45°−δ/2 and 45°+δ/2.
* One or no prescriptions are immediate.

For a longer list split it into three nonempty parts. By induction
produce three regions, each correct after omitting one part.
Their majority is correct everywhere on the list. This is the
usual pair interpolation argument for majority, also used in
[056bv](../base-types/056bv-many-zeros.md). What makes the
geometric application possible is that ordinary caps supply
every permitted two-ray prescription.

If q₀ = 2 and qₖ₊₁ = floor(3qₖ/2), depth k suffices for qₖ
prescriptions by splitting as evenly as possible. The successive
values are 2, 3, 4, 6, 9, 13, 19, 28, 42. A prescribed zero
perpendicular to any prescribed one may be dropped throughout.
For a maximal independent set only the 1s count.

## 2. A single pole

Write C(x) for the open 45° cap **in the space of poles** about x.
For prescribed 1s S and 0s Z the exact pole set is

    D(S,Z) = (⋂_{x∈S} C(x)) ∖ (⋃_{z∈Z} C(z)).

As before any zero with a blocker in S is redundant. With only 1s,
and S nonempty, we may orient the pole toward one member of S.
Then all of S must face the pole and all mutual products must be
positive, since each pair makes an angle strictly below 90°.
This fixes the signs of S up to simultaneous reversal. The
remaining pole set on this sheet is geodesically convex.

Two 1s x,y at distance δ give a lens. Orient x·y > 0. Put

    b = (x+y)/|x+y|,       a = (x−y)/|x−y|.

With the pole on the positive sheet the precise condition is

    cos(δ/2) (p·b) − sin(δ/2) |p·a| > 1/√2.

In particular the pole lies within arctan √(x·y) of b. In the
plane of the rays its allowed displacement from b is less than
45°−δ/2. At δ = 89°, for example, the latter half-width is
0.5° and even the widest half-width is less than 7.53°.

Here is an exact test using just triples. For any three distinct
members x,y,z of an independent S put

    a = |x·y|,    b = |y·z|,    c = |z·x|.

Call the triple bad if either

    (x·y)(y·z)(z·x) < 0,                                     (1)

or

    a + b + c + 2√(abc) ≤ 1.                                 (2)

Then **S fits a single open cap if and only if it has no bad
triple**.

To prove this, the absence of (1) lets us orient all products
positively by first making the products with one ray positive.
For these signs the distance of the convex hull of S from the
origin must exceed 1/√2. This suffices too, since the nearest
point normalised gives a pole by the projection inequality.
The nearest point lies in an exposed face of dimension at most
two and so is a convex combination of at most three points.
Indeed a chosen member of S has strictly positive product with
the whole hull, excluding the origin. Hence checking triples
suffices. Pairs are automatic.

For a triple with all products positive put A = 2 arccos √a,
and similarly B,C. For coefficients r,s,t ≥ 0, the quantity

    2|rx+sy+tz|² − (r+s+t)²
      = r²+s²+t² + 2rs cos A + 2st cos B + 2tr cos C

is positive for all nonzero such coefficients exactly when
A+B+C < 2π. Indeed at equality take three planar unit vectors
with successive gaps A,B,C. All gaps are below π. Their Gram
matrix gives the displayed expression, which is nonnegative
and vanishes for some strictly positive coefficients since the
origin lies inside the triangle. For a smaller sum increase all
three angles strictly to reach equality while keeping them below
π. This strictly decreases the expression whenever at least two
coefficients are nonzero. For a larger sum decrease the angles
and use the positive null combination at equality.

Finally A+B+C < 2π is equivalent to a+b+c+2√(abc) > 1.
Indeed it says √c > √((1−a)(1−b)) − √(ab), by taking the cosine
of C/2 and of π−A/2−B/2. Move the last term and square.
This proves the test.

## 3. What a partial colouring forces on three poles

The following three descriptions serve different purposes.

**Two poles already chosen.** On every prescribed ray where the
two agree they must give the prescribed bit. On rays where they
disagree the third pole must give the prescribed bit. Thus a single
region D from §2 gives all possibilities for the last pole.

**No poles chosen.** For each prescribed ray name one pole that
may disagree. Each of the other two must return the prescribed
bit. Write Sᵢ,Zᵢ for the 1s and 0s naming pole i. For this assignment
of names the full space of triples of poles is exactly the product

    D(S∖S₁, Z∖Z₁) × D(S∖S₂, Z∖Z₂) × D(S∖S₃, Z∖Z₃).

Taking the union over assignments of names is exact. A unanimous
vote allows any name.

On every triple of prescriptions impossible for one cap, the three
names must be distinct. Otherwise a single pole would have to
satisfy all three. Each pole must actually disagree at its named
ray in this triple. For positive prescriptions this gives a purely
finite answer.

> Join two 1s when they occur together in any bad triple of 1s.
> The whole set S is contained in a majority of three caps exactly
> when this graph has a proper three-colouring.

Necessity was just proved. For sufficiency, use the colours as
names. Each pair of colour classes contains no bad triple, so the
three single-cap fits are possible. This tests exact equality on X
if every ray outside S is blocked by S. Otherwise one must still
account for any prescribed, unblocked zeros.

**A negative triple already known.** Suppose a,b,c satisfy (1).
Name the poles after these rays, with the pole named a taking b,c
and missing a, and likewise for b,c. This is forced up to permuting
the poles. For each further 1, say x, count the negative triples

    abx, bcx, cax.

There must be one or three. Indeed multiplying the signs of all
four triples on a,b,c,x gives +1, since each pair appears twice.
Three would force x to have a name different from all three,
which is impossible. Exactly one fixes its name. For instance
if bcx is negative then x must have name a, so must be missed
by precisely the pole named a.

Consequently **there is at most one assignment of the 1s up to
permuting the poles**. To finish, check that each pair of name
classes fits one cap. If there are no unblocked prescribed zeros,
the resulting three intersections in §2 describe all solutions
and the three poles are independent choices. Any remaining zero
contributes the condition that at most one of the three poles
belongs to its cap.

As an example of a genuinely necessary second round, take the
four lines through the vertices of a regular tetrahedron centred
at the origin. They are independent, with representatives of
mutual product −1/3. Every triple is negative. The above test
rules out one round, and the bound in §1 achieves two on these
four rays.

## 4. How many connected pieces are necessary?

The sign obstruction has a geometric meaning even for regions
built by other rules. Let S be any nonempty finite independent
set. Form the sign matrix

    Hₓᵧ = sign(x·y),     x,y ∈ S,

using arbitrary representatives. Identify rows that agree up to
an overall sign. The number h of classes is independent of the
representatives.

**Theorem.** Among all open regions of the real projective plane
that avoid perpendicular pairs and realise S exactly on any given
finite X containing S, the smallest number of connected components
is **h**. Thus h = 1 for a selection with all triples positive.
If h > 1 then h ≥ 3. A majority of three ordinary caps requires
h ≤ 3.

For the lower bound a connected component containing points of S
avoids every line z⊥ with z in S. Orient each point of the component
toward one fixed member of S. Its sign row against S is constant
by connectedness. Hence each component accounts for at most one
class. The three members of a negative triple have distinct classes,
and if no negative triple exists the signs can all be made positive.

For the upper bound orient all of S toward one member. The rows
within a class are now identical, and all products within a class
are positive. Between any two classes all products have one fixed
nonzero sign. The same strict signs persist for the normalised
positive hulls of the classes by bilinearity. These compact connected
sets have disjoint projective images, since their sign rows still
differ. They have arbitrarily small connected open neighbourhoods
which remain disjoint and avoid perpendicularities both within and
between them, by compactness. Puncture the neighbourhoods at the
finitely many unwanted points of X. A connected open subset of a
surface stays connected on deleting finitely many points, since
paths can be rerouted in small discs. This attains h.

Finally a majority of three caps is the union of three pairwise
intersections. Each nonempty intersection is connected by §2
applied to the two poles as rays. Perpendicular poles give empty
intersection. Hence h ≤ 3 in one round.

This distinguishes a true sign obstruction from an angular
obstruction. With h = 1 the whole selection can be joined in a
safe region, but (2) may still prevent it fitting a circular cap.
