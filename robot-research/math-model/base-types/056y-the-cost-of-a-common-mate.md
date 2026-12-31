# A pair bound with the exact charge for each common mate

Use any finite family of distinct real rays in dimension three,
imposing all perpendicular pairs and all geometric bases.
Assume every ray occurs in a basis. For rays outside the bases,
(1) still holds and the equality descriptions ignore extra
neighbours of multiplicity zero.

A **mate** of a ray means another ray in a common basis.
An **extra neighbour** is a perpendicular ray outside every
common basis. For a ray v use

* r(v) for the number of bases through v,
* t(v) for the number of bases missing v and all its neighbours,
* k(v) for the sum of r−1 at its mates plus r at extra neighbours.

Then t(v) = T−r(v)−k(v), where T counts all bases.
Each basis missing v contains at most one neighbour of v.

**Hand theorem.** Suppose the family is uncolourable. Take two
distinct nonorthogonal rays v,z. Let y be their common perpendicular,
which can be absent, and put

    a = [v,y are mates] + [z,y are mates]

with both indicators zero if y is absent. Then

    t(v) ≥ r(z) + 4 − a,
    r(v) + r(z) + max(k(v), k(z)) ≤ T − 4 + a.                     (1)

The first inequality also holds assuming only that v cannot
receive zero. It gives the second by symmetry in a KS family.
The value of a distinguishes a shared mate from an extra neighbour
even when all perpendicular pairs are already known.

### Equality in the first inequality

* If y is an extra neighbour of v, **every neighbour of y other
  than v,z is a private mate** of y. Here private means that the
  ray occurs in exactly one basis.
* If y is a mate of v, take their basis B = (v,y,w). **Every basis
  meets B or has a perpendicular contact with B.** Among neighbours
  of y outside B other than z there is exactly **one** further
  contribution to k(y), a private extra neighbour or a mate in
  two bases. At w, outside B there are exactly **two** such
  contributions on distinct rays. Every other neighbour of
  y or w outside B, apart from z at y, is a private mate.

In particular when t(v) = 5, each nonorthogonal z of multiplicity
three has a common mate with v. There are at most min(2,r(v))
such z and none of larger multiplicity. For t(v) ≥ 6 there
is at most one such z of multiplicity t(v)−2.

## 1. Counting in a projection

Take v as pole. For each distinct nonorthogonal z the number d(z)
of bases through z untouched at v is

    d(z) = r(z) − [z,y are mates].

Indeed any contact with v in one of those bases would have to
use y. Use the independent projection groups of
[051l §§1–3](../connectivity/051l-quadrant-switches.md).
Write t = t(v) and w₀,w₁,w₂,w₃ for the four quadrant weights in
the group of z, each ray contributing its untouched multiplicity.
Then

    Σ wᵢ ≤ t,        max wᵢ − min wᵢ ≤ t−4.

In particular t ≥ 4. With y absent, z has a singleton group.
For y an extra neighbour of v there are at most two nonempty
quadrants in this group. In either case d(z) ≤ t−4. If y is a
mate of v then d(z) ≤ t−3, since a weight of t−2 would require
each other weight to be at least two. This proves (1).

## 2. Equality

For y an extra neighbour of v the whole weight of its group is
at most t−4 by 051l. Equality in (1) at v uses this entire
allowance on z. For each other neighbour u of y besides v,
its contribution d(u) is r(u)−1 for a mate and r(u) for an extra
neighbour. Hence all other contributions vanish.

For y a mate of v equality requires d(z) = t−3, so all four
weights are t−3,1,1,1 in cyclic order starting at z. Each is
contributed by one ray. The opposite quadrant to z uses one
other neighbour of y. Both adjacent quadrants use neighbours
of w, the opposite member of the pair of horizontals y,w.
The total weight t means that all t untouched bases contain
such a neighbour of y or w. All bases outside this list
already contain v or a neighbour of v, proving the claims at B.

The counts of exceptional z follow from 051l. At t = 5 at most
two rays can occur twice among the untouched bases. They need
distinct paired groups because one such group is exhausted by
weights 2,1,1,1. At t ≥ 6 at most one ray occurs t−3 times.

## 3. Simultaneous equality

If a = 1, equality cannot hold at both ends. Indeed, suppose
v,y are mates and z,y an extra pair. Equality at z leaves y
only private mates besides v and no other extras. This forbids
the further contribution required at y for equality at v. Thus

    k(v)+k(z) ≤ 2(T−4−r(v)−r(z)+a) − [a = 1].                    (2)

If a = 2 and both ends attain equality, write (v,y,w) and
(z,y,u) for the two bases. The required one further unit for
y at v includes r(u)−1, while that required at z includes
r(w)−1. All other terms coincide. Thus r(w) = r(u) ∈ {1,2}.
If both are two then y has no extras and only private mates
outside these two bases.

For example, consider T = 12 and r(v) = r(z) = 3 with v,y
mates and z,y an extra pair. Then k(v),k(z) ≤ 3, at most
one being three. If k(v) = 3 and B = (v,y,w), then

    k(y) = 2 + (r(w)−1) + 3 + 1 = 5+r(w).

Under the five-untouched bound k(y) ≤ 7−r(y) of
[024d](../single-centre/024d-five-untouched.md) through thirty
rays, both w and y are private. Hence y must have a second extra
neighbour, also private.


## 4. A sum around one threefold ray

Take T = 12. Suppose x has multiplicity three and all other
rays occur once or twice. Keep all rays in bases. Call twofold
rays ordinary, onefold rays private. Write m for extra degree,
C(v) = k(v)+r(v) and partition the neighbours of x into

* W and H, respectively its private and ordinary mates,
* P and Q, respectively its private and ordinary extra neighbours.

Sum over active rays, those distinct from x and nonorthogonal
to x. Then

    Σ_active v max(0,C(v)−5)
        ≤ #{w ∈ W with m(w)=1} + 3|H| + #{p ∈ P with m(p)=2} + 2|Q|.       (3)

Indeed (1) gives C(v) ≤ 5+a. Charge the excess above five to
the unique common normal y. There are three possible placements.

**y a mate of x but an extra neighbour of v.** Here a = 1.
For a positive charge equality is required. Then m(y) = 1 and
every mate of y besides x is private. This contributes at most
one per y, and gives the stated bound for W.

**y an extra neighbour of x but a mate of v.** Again equality
is required. Write B = (v,y,w). The equality description gives

    k(y) = r(v)+r(w)+2,          C(w) = r(v)+r(y)+r(w).

Here t(y) ≥ 5 without an order bound. At t(y) = 4 each group
carrying any positive weight would have weights 1,1,1,1 and
would come from a perpendicular pair of neighbours of y. Each
untouched basis uses three different groups, requiring r(y) ≥ 3.
Thus C(y) ≤ 7, giving C(w) ≤ 5. At most one unit can arise this
way in each basis through y. For y private the one further unit
of k(y) outside B besides x must be a private extra neighbour,
giving m(y) = 2 as claimed.

**y a mate of both v and x.** Then y belongs to H. Write
B = (v,y,w) for its basis away from x. Each of v,w can charge
at most two to y. If v charges two, equality gives

    C(w) = r(v)+r(y)+r(w) ≤ 6.

Thus these two rays charge at most three between them. To
reach three there must be a charge of two and an ordinary
mate of y besides x, since when both v,w are private the
display gives C(w) = 4. In that case the first placement
cannot also charge y. Otherwise the first placement brings
the total to at most three. This proves (3).

If every neighbour of x is private, then C(v) ≤ 6 throughout
the active set. If additionally k(x) = 4 then each active
ordinary ray has C(v) ≤ 5. Indeed t(x) = 5, so (1) at x for
such a ray v requires a = 1, with equality. By (2) equality
at v is impossible.


## 5. At most three private extra neighbours when all neighbours are private

**Corollary using the earlier computer-assisted bounds.** Suppose
the family of §4 is ray-critical, on 29 or 30 rays, and all
neighbours of x are private. Then

    2 ≤ k(x) = m(x) ≤ 3.

For the lower bound omit the three bases through x. If x had at
most one extra neighbour, colour the nine remaining bases with
that neighbour zero when needed, by
[057c](../type-costs/057c-one-and-two-terminal-table.md).
Erase the six private mates and select x. For the upper bound
k(x) ≤ 4 follows from 024d. Suppose k(x) = 4.

Each of the four unpaired neighbours p in P occurs in one
basis. The number of untouched bases containing a neighbour
of p is at most one by 051l, since t(x) = 5. Each ordinary
mate of p contributes one such occurrence. Each extra neighbour
other than x contributes its full multiplicity. Indeed an
active ray has at most one neighbour perpendicular to x.
Thus p has at most one ordinary mate, and then p has degree
three, with x its only extra neighbour.

At most two of the p have degree three by
[058 §4](../neighbourhood-types/058-deleting-a-closed-neighbourhood.md).
Equivalently, if three had degree three, omit their bases, give
x zero on the remaining nine by 057c and select each of the
three p whose basis was missed.

The number of ordinary rays is five or four, since the total
number of occurrences is 36 and x uses two repeats. They are all
active and at most two can occur in a basis at an unpaired p.
Among the five untouched bases at most two rays repeat by 051l.
This forces order 30, exactly two degree-three p with one
ordinary mate each, and exactly two repeated rays in the five
untouched bases. Each of the remaining two p must have an extra
neighbour besides x and so contributes one to its group's weight.

Count the fifteen slots of the untouched bases. The two
repeated rays force two different paired groups of weight
five each. The four unpaired groups contribute one each.
Both members of the third pair of mates of x are private,
so each has an extra neighbour by criticality. Each such
neighbour occurs only in untouched bases, again by uniqueness
of the common perpendicular. Thus the groups require at least

    2·5 + 4 + 2 = 16

slots, a contradiction.
