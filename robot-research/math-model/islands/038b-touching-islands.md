# When islands touch

Let X be a finite family of distinct real rays in dimension
three with T specified orthogonal bases. Keep all perpendicular
pairs. Suppose X is uncolourable. Discard rays in no specified
basis. A ray is private if its multiplicity r(x) in the list is
one. Work on the unit sphere with antipodes identified. Use unit
representatives and c = 1/√2.

An island is an open region on which S = {x : |p·x| > c} is
constant and misses just one specified basis F. Remove the
boundary circles when defining these regions, as in
[038](038-sharp-island-area.md). Say that two different islands
**touch** if their closures meet. This note classifies all such
meetings. See also [round 33 §3](../../notebook/33-the-pattern-rule.md)
on the shape of the islands.

**Results.** When two islands touch, all rays changing selection
form a perfect matching of perpendicular pairs, with no other
perpendicularities among them. If the missed basis changes, a
single pair transfers the failure between two disjoint bases.
All other changes just exchange two private rays within one basis.

* At a single point there are at most two different missed bases
  among all incident islands.
* On a given island there are at most **three points** where it
  touches islands with a different missed basis. In the case
  of three, its selected rays are exactly the non-axis rays in
  a single closed octant of its missed basis.
* In Conway–Kochen 31 and Peres 33 there are respectively **16
  and 48 touching pairs**. Every one changes the missed basis,
  and every one exchanges just two rays. Each island has at
  most two neighbours in these examples.

## 1. Single failures and cap intersections

Any independent selection S missing just one basis is maximal
as an independent set. An unselected ray in an already met basis
is blocked there. Adding any other unblocked ray would meet the
missed basis as well. In particular S has at least two members,
since no ray is perpendicular to all three axes of the missed
basis.

So the island of S is exactly the intersection of its open
45° caps, if nonempty. Every unselected ray then has absolute
product strictly below c by its blocker. The selected rays
oriented towards a common point have pairwise positive dot
products, by the strict angular triangle inequality. These
orientations are unique up to simultaneous reversal. The
intersection is connected by normalized line segments. Its
closure is the intersection of the corresponding closed caps,
by joining any candidate boundary point to an interior point.
Equivalently one can use absolute products for the closed-cap
test. Indeed any representatives chosen towards the boundary
point have nonnegative mutual products and none can be zero.

## 2. A local count, including multiple ties

Fix any potential meeting point p. Select all rays with
|p·x| > c. Among the ties |p·x| = c, perpendicularity is a
matching, possibly with isolated vertices. Indeed, orient two
perpendicular ties x,y towards p. Then

    p = (x+y)/√2,           y = √2 p − x.

In particular no tie has two possible partners. All other
perpendicularities are excluded among the strict selections
and ties. A basis with a tie has no strict selection.

Let u be the number of bases containing neither a tie nor a
strict selection. For a tied pair x,y let t(x,y) be 1 if their
joint basis is specified and 0 otherwise. Complete the strict
selections by any independent set of ties. The least possible
number of missed bases is exactly

    u + Σ_{paired x,y} (min(r(x),r(y)) − t(x,y)).               (1)

Indeed take all isolated ties and one member of each pair,
preferring the larger multiplicity. There is no interaction
between different pairs, even via the basis requirements.
Leaving both members out costs strictly more. Formula (1)
is at least one by uncolourability. Compare
[062b](../frame-cover/062b-spinning-a-frame.md) for a different
use of the same tie matching.

At every point of the closure of an island, its selection is
one such completion with one failure. Hence (1) is one and
only equal-multiplicity choices can vary between incident
islands. There are just two kinds of variable pair.

1. For zero contribution the two rays are private and share
   a specified basis. Switching them has no effect on the
   missed basis.
2. For contribution one, either both rays are private and have
   different bases, or both have multiplicity two and share
   one specified basis. Each ray has exactly one basis outside
   the possible joint basis. These two outside bases F,G are
   disjoint. A common ray would have to be the common normal
   of x,y, forcing both bases to contain x,y. Switching the pair
   exchanges which of F,G fails.

There can be at most one pair of the second kind. This proves
the matching and transfer assertions, including when many
islands meet. If the list contains **all** geometric bases, in
the private transfer case the common normal of x,y is absent.

There is an exact test for which completions with one failure
are incident islands. In the tangent plane at p each selected
tie x requires

    h·(x−cp) > 0.

A single h satisfying all these inequalities suffices, by
moving a small distance in that direction. It is necessary by
subtracting the p-component of a nearby interior point. Thus
choices at many paired ties need not be independent for actual
islands, even when they are independent in (1).

## 3. At most three transfer points

On an island S missing F, consider any touching island that
meets F. The newly selected y in F must have a **unique**
blocker x in S. Indeed all its blockers must change and the
changed rays form a matching. Thus y determines x and there are
just two candidate points (x±y)/√2. At most one is in the
closure of S. Orient all selected rays consistently with x.
A second selected ray z would have to satisfy z·(x±y) ≥ 1
at both points, implying z·x ≥ 1.

This proves both the three-point bound and the fact that any
two distinct islands can touch at only one point. For the latter
claim use any ray exchanged between them. The same proof applies
also when the missed basis is unchanged.

Suppose all three points occur. Use F as coordinate axes eᵢ
and choose signs so the island lies in the positive octant.
Indeed it stays in one octant since all three absolute coordinates
are below c. The transfer at eᵢ takes place at

    pᵢ = (eᵢ+xᵢ)/√2,

where xᵢ is the unique selected blocker of eᵢ with both other
coordinates positive. A zero or opposite sign would preclude
a strict product above c inside the island. Every other selected
ray z satisfies

    zᵢ ≥ 1−z·xᵢ > 0.

Consequently S consists of x₁,x₂,x₃ and strictly positive rays.
Conversely any non-axis ray in this closed octant has positive
dot product with them all, hence belongs to S by maximality.

In the language of [056 §3](../base-types/056-six-after-deleting-a-basis.md),
every interior triple therefore contains the positive octant.
For each i there is exactly **one** side basis whose normal
has matching nonzero signs. Indeed this normal must be xᵢ,
which has exactly one basis outside its possible joint basis
with eᵢ. In that outside basis its two mates must be interior,
since neither is eᵢ or the other possible plane ray. If
h of the axes have multiplicity two, then r(eᵢ) = r(xᵢ) ≤ 2
for all i and the positive interior rays cover exactly T−4−h
bases.

## 4. An exact three-ray test

For any independent S of at least three rays, its open caps
intersect precisely when the following conditions hold on every
triple of distinct members x,y,z.

* The product (x·y)(y·z)(z·x) is positive.
* For u,v,w the three absolute dot products,

      u+v+w+2√(uvw) > 1.                                      (2)

The sign condition orients the whole set to have positive
products, by orienting towards any one member. Let a be the
point closest to zero in the convex hull of these oriented
vectors. It is nonzero and a·x ≥ ‖a‖² for every x, by
differentiating along segments. Thus the caps meet just when
‖a‖ > c. Necessity follows by taking dot products with a
common cap centre. The minimizing point lies in the convex
hull of those x for which a·x = ‖a‖². These are coplanar,
so it is a convex combination of at most three of them.
Single points and pairs always give norm above c.

For three points, if u+v+w ≥ 1, any convex combination with
coefficients λᵢ has squared norm at least

    Σ λᵢ² + 2 min_{i<j} λᵢ λⱼ ≥ 1/2.

The last step combines the two smallest coefficients. For
positive coefficients the bound is strict unless all products
are equal, in which case the displayed lower bound is 5/9.
The boundary reduces to pairs.

Otherwise the triangle has acute angles since, for example,
1−u−v+w > 0. Its closest point to zero in the affine plane
is the circumcentre, inside the triangle. Take the Gram matrix
A of the three unit vectors and the all-ones matrix J. Squared
norm above 1/2 throughout the affine plane is equivalent to
positive definiteness of 2A−J. Indeed the quadratic form here
is twice the squared norm minus the squared sum of coefficients.
On nonzero coefficient vectors of sum zero it is positive by
affine independence. The first two leading minors are positive,
and the determinant is

    16uvw − 4(1−u−v−w)².

This gives (2). The weak test with ≥ allows a single boundary
point, which does not count as an island.

## 5. Exact counts

Use all geometric bases. The [checker](island_sites.py) enumerates
independent selections missing just one basis, applies §4 and
tests the two bisectors from §3 for each candidate meeting.

| System | One failure | Islands | Missed bases represented | Zero neighbours | One | Two |
|---|---:|---:|---:|---:|---:|---:|
| Conway–Kochen 31 | 66 | 52 | 17 | 30 | 12 | 10 |
| Peres 33 | 200 | 64 | 13 | 4 | 24 | 36 |

All rejected selections here already have a negative triple
product. In the 31, eight touching pairs use two private rays
and eight use two twice-occurring rays. Another sixteen pairs
of islands exchange just two perpendicular rays but fail the
bisector test. All 48 touches in Peres use two private rays.
Each site in either system belongs to exactly two islands.

Run in this directory with assertions enabled.

    python3 -B island_sites.py

The checker uses integer linear combinations of square roots of
squarefree integers, clearing a common denominator of the scalar
products. Signs are certified by integer square roots and a
checked error bound. Equality is accepted only when all
coefficients cancel.
