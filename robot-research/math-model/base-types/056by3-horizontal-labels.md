# Two tests at a horizontal label

Let R be the union of T geometric bases of real rays in
dimension three. Require all perpendicular pairs. Suppose
a ray X outside R cannot receive one when adjoining it with
its pair constraints. Call a ray horizontal if perpendicular
to X. Each base contains at most one horizontal, its label.
A base with a label gives a binary pair, and all others are
called full.

Here are two local tests that charge the other bases at
an individual label. The first is a hand argument. The
second uses the angular blocker theorem at T = 9.

## 1. Two bases missing two neighbourhoods

For any ray y, present or absent, let L(y) be the bases
containing y or a ray perpendicular to it.

**Theorem.** Take any v in R nonorthogonal to X. Let h be
the common perpendicular to v,X. Then

    |L(v) ∪ L(h)| ≤ T − 2.                                         (1)

Take v vertical. Orient all rays nonorthogonal to it
towards v and project them onto v⊥, including X in this
step. Use the quadrant construction of
[051l §1](../connectivity/051l-quadrant-switches.md).
Choosing all active projections in any open quadrant away
from boundaries extends, with v at zero, to meet all bases
in L(v). This works with X present, so long as its direction
lies in the chosen quadrant, which selects X.

Take the direction of X as angle zero. Use either quadrant
adjacent to zero, slightly shifted to include zero in its
interior. Every basis outside L(v) has three projected
directions with consecutive gaps strictly between 90°
and 180°. Indeed each smaller pairwise gap exceeds 90°
by subtracting their positive v components. Consequently
at least one direction is strictly within 90° of zero.
Thus **at least one** of the two choices hits this
basis for every sufficiently small shift.

For a basis outside L(v) but in L(h), **both choices**
work. Such a basis contains a neighbour of h. This ray
projects along the direction of X, in which case both
quadrants hit it, or in the opposite direction. In the
latter case the other two directions are strictly within
90° of zero. They lie on opposite sides since their
separation exceeds 90°. This proves the claim for both
sufficiently small shifts.

If at most one basis remained outside the union, choose
one of the two quadrants hitting it. Finiteness lets us
use a shift small enough for all the other bases and
missing every boundary direction. This would meet every
basis with X selected.

Write r(y) for basis multiplicity and K(y) = |L(y)|−r(y).
For present rays K is the sum of r−1 at mates in a
basis and of r at all other perpendicular neighbours.

* For a pair (h,v,w) with label h, (1) gives

      K(v)+K(h) ≤ T−4+r(w).

* If h belongs to R but shares no basis with v, then

      K(v)+K(h) ≤ T−2.

Indeed the intersection of L(v),L(h) contains just the
bases through v, h or their common perpendicular w. Any
other basis would supply a square. In the first case
the size is r(v)+r(h)+r(w)−2. In the second w is absent
and the size is r(v)+r(h).

Here is the first inequality directly in terms of a label.
Among the T−r(h)−K(h) bases outside L(h), **at least two**
have no perpendicular contact at v. This holds separately
for either member of a pair through h, regardless of
the number of blockers at its mate.

## 2. Charging each semicircle

Now take T = 9 and k binary pairs, F = 9−k full bases.
For each horizontal h write g = r(h). Count by ρ(h)
the full bases containing a neighbour of h. This includes
all repetitions of the 2g leaves, the members of its pairs.
Write p for the number of good pairs at h, meaning pairs
where each leaf has blockers on both sides according to
[056ae](056ae-blockers-on-both-sides.md). We can use any
retained active constraints in that theorem.

In the plane X⊥ take a unit direction U perpendicular
to h. Represent every other label z nonorthogonal to h
with h·z > 0. Write q⁺, q⁻ for the sums of r(z) over
the two possible signs of U·z. Ignore labels perpendicular
to h.

**Theorem.** For p ≥ 1,

    ρ(h) + p + 1 ≤ F + min(q⁺,q⁻).                               (2)

The same holds for p = 0 if some pair there has blockers
on one common side at both leaves.

To see this use [056by §3](056by-six-pairs-in-two-planes.md).
Orient blockers at h towards h and project into h⊥. At a
good pair we need both directions on each leaf line. Each
line has nonzero component on U, since X is absent. Thus
each open semicircle cut out by the line X contains 2p of
the required directions.

Consider the positive semicircle U·y > 0. A blocker must
occur in a basis outside L(h). Indeed it hits a leaf and
occurs in a basis disjoint from that pair's original basis.
If this basis contained another neighbour of h, the leaf
and that neighbour would coincide by uniqueness of the
common perpendicular to h and the blocker. Nor can that
basis contain h itself. A blocker from a pair at z satisfies
z·y = 0. Resolving z along h,U shows that U·y is negative
when U·z is positive, and conversely. A label perpendicular
to h would give U·y = 0. Hence at most F−ρ(h)+q⁻ bases
can supply these directions.

Measure angular positions from the start of this semicircle.
The 2p required directions consist of p positions
0 < α₁ < … < αₚ < 90° and their translates by 90°.
From a single supplying basis, projected directions are
separated by more than 90°. This permits at most two
directions in the semicircle. In fact **both** αₚ and
α₁+90° are within 90° of every direction on the list.
Assign each required direction to a supplying basis.
The two indicated directions must each be alone. The count
of bases used in this semicircle is therefore at least

    2 + (2p−2)/2 = p+1.

The same applies to the opposite semicircle, proving (2).
For the p = 0 variant, take two blockers on the common side.
After reorienting towards h they project along the two
perpendicular leaf lines with X components of the same
sign. Thus they have opposite U signs, so each semicircle
needs at least one supplying basis.

## 3. Spending a deficient pair

Suppose p ≥ 1 and at least one pair is deficient. In addition
to (2) we have

    ρ(h) + p + 2 ≤ F + max(q⁺,q⁻).                               (3)

Choose one blocker at each leaf of the deficient pair. If
both required directions occur in the same semicircle then
that semicircle has the full list for p+1 pairs, costing at
least p+2 supplying bases as before.

Otherwise measure angles separately from the start of
each semicircle in the same rotational sense. In one of
them the extra direction has angle β strictly between
0° and 90°, and in the other it has angle β+90°. Indeed
the two added directions are perpendicular.

In the first semicircle both previously isolated directions
αₚ and α₁+90° must remain alone unless β < α₁. In the
second both must remain alone unless β > αₚ. The two
exceptions cannot hold together. Thus at least one
semicircle has 2p+1 required directions including two
that must each be supplied alone. This costs p+2 bases,
as asserted.

In particular, when p = g−1 ≥ 1 and one semicircle has
only p+1 available supplying bases, the deficient pair
must have an **extreme angular residue** among the g
pairs. Indeed the extra direction in that semicircle
requires β < α₁ or β > αₚ respectively. This last assertion
assumes a common side at the deficient pair so the two
additional directions lie in different semicircles.

## 4. Consequences with at most one deficient pair

Suppose the contact bound of 056ae excludes two repairs,
including at one pair. This works at k = 5 with at most
24 distinct contacts. At k = 6 one may use the stronger
[056by §2](056by-six-pairs-in-two-planes.md) with at most
26 contacts. Its argument applies also to two repairs in
one pair. They are never added simultaneously, so no
extra cost for a contact of additions is needed.

Then p ≥ g−1, and when p = 0 the common-side condition
holds. Write ε(h) = g−p, so the sum of ε over labels is
at most one. For **every** label we have

    ρ(h) ≤ F − g − 1 + min(q⁺,q⁻) + ε(h).

When g ≥ 2 and q⁺ = q⁻, (3) lets us omit ε(h) entirely.

* With multiplicities 3 and 2 at k = 5 write A,B for
  the two labels in that order. Then ρ(A) ≤ ε(A) and
  ρ(B) ≤ 1+ε(B). Even one repeated leaf of A therefore
  places the sole exception at A and precludes every
  other neighbour of A in the full bases. Moreover the
  deficient pair at A is one of the two extreme residues,
  by §3 on the semicircle with no supply from B.
* With multiplicities 3,2,1 at k = 6 the threefold label
  A satisfies ρ(A) ≤ ε(A), since the smaller q is at
  most one. When all the other labels contribute to
  one side or are perpendicular to A, the exception is
  at A and **no full basis contains a neighbour of A**.
* With multiplicities 2,2,2 at k = 6, if all three lines
  fit in a closed 90° sector in X⊥, consider its two
  extreme labels. At each the smaller q is zero. At most
  one of the six full-basis incidences tested by these
  two labels and the three full bases can be positive.
