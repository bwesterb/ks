# Projected signs without choosing an azimuth order

This is a way to test abstract lists of contacts among active
rays relative to a real pole x in dimension three. It combines
the local sign rules of
[057zd §3](../azimuth-order/057zd-five-untouched-bases.md) with
the blocker-side constraints of
[056ae](056ae-blockers-on-both-sides.md). We can apply the
rules **before** choosing any cyclic order. The unknowns are
signs, and several of the constraints are affine equations over
the two-element field.

The method permits repeated formal slots. Assume all eligible
rays are distinct from x and nonorthogonal to it. Orient unit
vectors towards x. Let

    [a,b] = sign x·(a×b),        G(a,b) = sign(a·b).

Full contexts are orthogonal triples. Binary contexts consist
of two perpendicular rays spanning x. A contact between contexts
is a perpendicular pair of eligible slots known to come from
**disjoint original triples**. Include all edges within each
context too. There can be unlisted perpendicularities.

## 1. Two-sided blockers

First take a binary pair t,s with a contact a at t and a contact
b at s. Then

    G(a,b) = [a,s] [t,b] = [t,a] [t,b].                            (1)

Indeed t,s and their unit normal h form an orthonormal basis. In the
dot product only the h coordinate contributes, and neither a
nor b is in the plane of t,s. Their coordinates along h give the
signs in the last expression up to a common factor. The projected
directions of t and s are opposite.

Thus in the matrix of signs between the two blocker lists,
**every row is either the first row or its negative**, and
similarly for columns. If both slots have blockers on both sides,
every row and column has both signs. With two blockers at each
slot the negative entries form a matching.
This gives a local test even when few signs are known.

For example, suppose a₁,a₂ are the only blockers of t, each in
a binary pair with partner a₁′,a₂′. A blocker b of s cannot be
perpendicular to **both** a₁′ and a₂′ if t needs blockers on both
sides. Indeed both G(aᵢ,b) would be positive from the expansion
of x in that pair, contradicting (1). This conclusion applies
to the nonexceptional pairs of 056ae. It uses no global order.

## 2. Sign variables

Use one planar direction per full slot and one per binary
context. Give the second slot in a binary context the opposite
direction. Arbitrarily small generic angular perturbations of
these directions, retaining this opposition, make the projected
lines of different variables distinct. These are formal signs,
without assuming the perturbed angles realise the original
system. Preserve all nonzero determinant signs and all strict
separations above 90° for perpendicular rays. The latter hold
before perturbation since their projections have negative dot
product.

Write D(a,b) for the resulting determinant sign when the slots
use different variables. On a pair a,b of **distinct neighbours**
of an active i the original determinant never vanishes. Indeed
projection along x onto x⊥ is injective
on the plane perpendicular to i. Hence D(a,b) = [a,b] there.
In particular a,b cannot be partners in a binary pair. Use
this rule only with a guarantee of distinctness. For instance
contacts guarantee that their two contexts have disjoint slot
sets. Different binary contexts also cannot share active rays
by uniqueness of the other endpoint.

Encode positive signs by zero and negative signs by one. Products
become sums modulo two. For n direction variables we need only
n(n−1)/2 unknown bits for all D. Reverse a pair of arguments or
negate one direction by toggling the constant bit.

* A full orthogonal triangle a,b,c gives D(a,b) = D(b,c) =
  D(c,a), since its three projected directions have pairwise
  separation above 90°. This works for any known triangle.
* For an active i and two of its neighbours a,b whose directions
  use variables different from i, put f = D(i,a), g = D(i,b),
  h = D(a,b). If f and g differ then h = f. The directions
  of a,b lie in the two different quarters of the semicircle
  opposite i. When f = g they lie within one quarter, giving
  G(a,b) positive. In this last statement even an unperturbed
  separation of 90° would suffice, as both heights are positive.
* Thus when i is a binary slot with just two blockers a,b
  required to be on opposite sides, put the same cyclic sign
  equalities on i,a,b as for a triangle. When both slots t,s
  of a pair each have one blocker and the two blockers must lie
  on the same side, impose D(t,a) = D(t,b). These uses are
  strict because a contact at a binary slot cannot lie in the
  plane of its context.

For four different direction variables the three signs

    D(a,b)D(c,d),      −D(a,c)D(b,d),      D(a,d)D(b,c)

cannot all agree. The actual three products of planar
determinants of the perturbed vectors sum to zero by expansion.
Whenever two signs here are known equal we may impose that
the third is opposite.

## 3. Propagating dot-product signs

On any edge walk a,i,j,b with a distinct from j and b distinct
from i, use

    G(a,b) = D(a,j) D(i,b).                                       (2)

To see this use the frame i,j,i×j. Only the last coordinates of
a,b contribute to their inner product. The two determinants in
(2) have the signs of the negatives of these last coordinates,
by positive overlap of i,j with x. They are nonzero by §2.
This is the three-edge rule of 057zd. Different walks for a,b
give affine equalities, even before G(a,b) is known numerically.

For three distinct neighbours a,b,c of an active i, and any
eligible z, the three terms

    (x·(b×c))(a·z),      (x·(c×a))(b·z),      (x·(a×b))(c·z)

sum to zero. This follows by the planar determinant relation in
the plane perpendicular to i. Each cross product is parallel to
i. If two terms have the same known nonzero sign, the third has
the opposite sign. For example when the first two agree, impose

    G(c,z) = −D(a,b) D(b,c) G(a,z).

As in 057zd this works even when z belongs to the triple of
neighbours. Formula (2) and this rule only use determinant signs
known to agree with the original ones.

The following initial and further signs cost no order search.

* Every active ray has a positive dot product with some member
  of each full or binary context by positive expansion of x.
  Thus if all but one are known nonpositive, force the last one
  positive. In a binary pair, if the two signs are known equal
  and nonzero then both are positive.
* A contact between binary contexts implies strict positivity
  for the three other products across them. For the two opposite
  slots use 1−(x·a)²−(x·b)² > 0 at the contact a,b. Equality
  would make them a single binary context.
* In each binary pair let the short slot be one with squared
  height at least one half. Two such slots in different pairs
  have positive dot product. Their components along x dominate
  the product of their projected lengths. Equality causing
  orthogonality would again require a single binary context.

## 4. Checking a partial system

Keep each known nonzero G as an affine expression in the
determinant bits. A second expression for the same sign gives
an equation. An expression for a known zero is a contradiction.
Initially use (2), triangles, and any required blocker sides,
then reduce by ordinary elimination. Two reduced expressions
agreeing or differing by the constant bit are now known equal
or opposite. Apply the implications in §§2–3 and repeat. It is
safe to stop after any number of rounds since only a contradiction
is used to discard a system.

In the application to three full and six binary contexts, n = 15,
so 105 unknown bits and a constant bit suffice. The procedure
can retain each expression within a single unsigned 128-bit
integer. The projected test permits remaining sign choices
that would fail an actual cyclic order search.
