# The extra overlap from real incidences

In the circle inequality of
[101c](101c-overlap-at-any-multiplicity.md), the two sides
of a mark graph are real projective points and lines. This
gives a stronger result than using just the absence of
a four-cycle. All the bounds below are by hand.

**Theorem.** In 101c replace C(h), the total credit for h
marks at a ray in one direction, by

    C(0) = C(1) = 0,       C(h) = (h−d(h))/2    for h ≥ 2,

    d(2) = 1/3,       d(3) = 7/60,
    d(h) = 1/(h²+h−5)    for h ≥ 4.

This works with arbitrary multiplicities in the same graph.
The bridge improvement of 101c §3 still applies. For equal
mark lengths the fractions per incident basis become

| Multiplicity | New share | 101c share | Ratio of new share to 1−1/h |
|---:|---:|---:|---:|
| 2 | 5/12 | 5/12 | 5/6 |
| 3 | 173/360 | 10/21 | 173/240 |
| 4 | 59/120 | 51/104 | 59/90 |

For unequal lengths gᵢ in one direction, still use the
sorted sum Φ of 101c with the new C. The lower bound
C(r)/(r−1) times Σgᵢ−max gᵢ still holds at multiplicity
r ≥ 2. Indeed C(h)/(h−1) decreases, since d(h) ≤ 1/h.

The last two shares in the table are simultaneously sharp
for a bound based just on degrees in real mark graphs.
A regular pentagon gives equality in §5.

## 1. Counting pairs in the real projective plane

As in 101c, at one angle take one edge for each missed basis.
Its ends represent the two directions of marking. Identify
ends on the same side carrying the same marked ray, keeping
any unmarked end as a fresh vertex. It suffices to show

    Σ C(h) ≤ m−1

in each connected component with m edges, where h ranges
over vertex degrees. We may prune leaves, since their credit
is zero and C increases by at most one per step. A tree
satisfies the bound directly by C(h) ≤ h−1. The proof
after splitting bridge ends also works, since vertices
created by splitting are leaves.

Thus consider a component with minimum degree two.
Each vertex on the first side is a projective point, the
ray of its mark. Each vertex on the second side is the
projective line perpendicular to its ray. Points are distinct
and lines are distinct. All graph edges are incidences.
We need not have every incidence. Write a,b for the numbers
on the two sides, taking 3 ≤ a ≤ b by duality. The points
are noncollinear, since otherwise there would be just one
possible line of degree at least two. The dual also holds.

Put Dₙ = n²−n−6 and u(h) = h²+h−6. We claim that

    Σ_{second side} u(h) ≤ Dₐ,       Σ_{first side} u(h) ≤ Dᵦ.    (1)

For a noncollinear set of a points let nⱼ count all spanned
lines containing exactly j points. Then

    Σ j(j−1)nⱼ = a(a−1),       Σ (3−j)nⱼ ≥ 3.

The inequality is Melchior's. For completeness, dualize
to an arrangement of projective lines and lift to great
circles. The numbers of vertices and edges are respectively
2Σnⱼ and 2Σj nⱼ. Every face has at least three sides.
Indeed three nonconcurrent lines already divide the sphere
into triangles containing no antipodal pair even in their
closures. A digon would need antipodal vertices. Euler's
formula and the count of face sides now give the inequality.

Subtract twice the second sum from the first. This gives
Σ u(j)nⱼ ≤ Dₐ. Since u is increasing and nonnegative
for j ≥ 2 we may omit lines and count fewer incidences
on any retained line. Duality finishes (1).

## 2. A convex bound

It remains to show that Σd(h) ≥ 2. Use the convex decreasing
function

    φ(w) = 1/3 − 13w/360          for 0 ≤ w ≤ 6,
           37/240 − w/160         for 6 ≤ w ≤ 14,
           1/(w+1)                for w ≥ 14.

Its pieces agree at the ends and the slopes increase.
At every integer h ≥ 2 we have d(h) = φ(u(h)).
By (1) and convexity it suffices to prove

    G(a,b) = b φ(Dₐ/b) + a φ(Dᵦ/a) ≥ 2.                         (2)

We prove this except at (8,8), (9,9) and (9,10), then
take care of those sizes directly.

First suppose a ≥ 15. For w ≥ 29/3 we have
φ(w) ≥ 1/(w+1), by factoring the difference on the
middle piece. If Dₐ/b ≥ 29/3, the same holds for Dᵦ/a,
and

    G(a,b) ≥ b²/(a²−a+b) + a²/(b²−b+a) ≥ 2

by the identity of 101c §2. Otherwise b ≥ 22, since
D₁₅ = 204. The first term alone is above
22 φ(29/3) = 66/32 > 2.

For a ≤ 14 it suffices to take b ≤ 16. Indeed for real
b ≥ 16 the first term has derivative at least 37/240
where differentiable, since Dₐ/b < 14. The second term
uses the reciprocal piece. The magnitude of its derivative
is at most

    a²(2b−1)/(Dᵦ+a)² ≤ 392/(b(b−2)²) ≤ 1/8.

Thus G is increasing there.

## 3. Small sizes

Both affine pieces bound φ from below everywhere.

* For b ≤ 7 the first affine piece gives (2). In fact
  n/3 − 13Dₙ/360 is at least one on [3,7], by concavity
  and the two endpoints.
* For 10 ≤ a ≤ b ≤ 16 use the second affine piece.
  The concave function 37n/240 − Dₙ/160 has endpoint
  values 61/60 and 241/240, both above one.
* Otherwise, with b ≥ 8, use one of each. We get

      G(a,b) ≥ H(a,b) = b/3 − 13Dₐ/360 + 37a/240 − Dᵦ/160.

  This is increasing in b through 16 and concave in a.
  For a ≤ 7 use H(3,8) = 169/60 and H(7,8) = 32/15.
  For a = 8 use H(8,9) = 1451/720 when b ≥ 9. For
  a = 9 use H(9,11) = 97/48 when b ≥ 11.

For the three exceptional sizes the second affine piece
still gives a bound for either side. Each vertex of degree
two improves that bound by 43/240, the difference at zero.

* At (9,10) the side of size ten has u sum at most 66.
  Without degree two all ten degrees are three, since
  changing a three to four costs eight. This gives 7/6.
  With a degree two the improved affine bound is larger.
  The other side gives at least 69/80.
* At (9,9) each side has u sum at most 66. A degree two
  gives at least 39/40 + 43/240 > 1 on that side. Otherwise
  at most one vertex can be of degree four and the rest
  must be of degree three. The bound is 8·7/60 + 1/15 = 1.
* At (8,8) the initial affine bound is 221/240 on each
  side. A single degree two anywhere gives the desired sum.
  Otherwise both sides have only degrees three, since the
  u sum is at most 50 per side.

## 4. Eight points and eight triples

The remaining possibility would have eight distinct points
and eight distinct lines with three listed incidences at
every point and line. At each point the three lines use
six of the other points. Hence the pairs missing from the
listed triples form a perfect matching. No listed line can
contain a further point, since that point would then have
three missing pairs. Here we use uniqueness of the line
through any two points.

Name one missing pair D,D′. The two lines L,M whose triples
omit both D,D′ partition the other six points into two triples.
Indeed each of those points has one listed line to D and one
to D′. Within the six points the missing pairs go between
L and M. Use them to give the two triples corresponding
labels.

Project from D to send L to M. The three lines through D
give a bijection of labels, with no fixed label. The same
holds from D′, with no agreement between the two bijections
by uniqueness of lines. They must be the two opposite
three-cycles.

One projection followed by the inverse of the other is a
real projectivity of L cycling its three points and fixing
the intersection of L and M. Send that fixed point to
infinity. The resulting affine map cannot cycle three
real points, since it is monotone. This finishes the proof.

## 5. Why both shares cannot increase

Take five vertices of a regular pentagon in an affine chart.
Of the five directions of their joining lines choose four,
adjoining the four points at infinity of these directions.
In each chosen direction take both joining lines, and
also take the line at infinity. Each direction pairs four
vertices and leaves one unmatched, with a different unmatched
vertex for each direction by pentagon symmetry.

This gives nine points and nine lines. On each side the
degrees are eight threes and one four. Thus Σd(h) = 2.
In particular one cannot increase either C(3) or C(4)
while keeping the other fixed in the general estimate on
connected mark graphs.

These incidences really can be used as marks. Make a
generic projective change of coordinates, representing each
point by its ray and each line by its perpendicular ray.
We can avoid perpendicularities within either side and
coincidences across the sides. Each is a proper algebraic
condition on the change of coordinates. Use one basis for
each incidence, completing the perpendicular pair in it.
No third ray is a marked ray, since that would give a
perpendicularity within a side. Give the point rays small
arcs centred at one angle and the line rays small arcs at
the antipodal angle. Leave all other rays inactive. A
common angle halfway between the two centres gives exactly
the stated graph.

This establishes sharpness for the local graph estimate.
It does not require the example to be uncolourable or
its arcs to arise from one particular pole.
