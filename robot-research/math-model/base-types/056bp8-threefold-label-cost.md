# A threefold horizontal label and one extra neighbour

Let R be the union of exactly nine geometric bases of
distinct real rays in dimension three. Require all
perpendicularities. Suppose a prescribed pole v cannot
receive one. When adjoining v impose only its pair
constraints. Write N for the number of active rays,
meaning those in R nonorthogonal to v. A basis with an
inactive ray gives a binary pair, with that ray as its
horizontal label. The remaining bases are full.

**Theorem, computer-assisted.** Suppose a horizontal label
x occurs three times.

* At most one full basis contains a neighbour of x.
* If x has an active perpendicular neighbour y besides
  its six partners in the three pairs, then **N ≥ 21**.
  Thus |R| ≥ 24, rising to 25 at six binary pairs.

**At ten geometric bases forcing an ordinary ray u to
one**, any threefold x perpendicular to a mate v of u
requires at least 26 covered rays. At 26 the mate v has
only one covered neighbour besides x outside its wing.
Indeed [056bp7](056bp7-the-other-repeated-rays.md)
supplies y. Omit the wing of v as there, losing two
covered rays. The nine bases remaining forbid v at one.
This excludes the 25-ray equality pattern in 056bp7 §4.

## 1. Count the blockers

The pole lies outside R by [027c](../zero-arcs/027c-nine-required.md).
By [056by8](056by8-threefold-and-another-ray.md),
there are k = 5 or 6 binary pairs, with k−2 different
horizontal labels. Apart from x the labels are private.

The proof of 056bp7 §§2–3 applies here with K the number
of full bases containing a neighbour of x. We give the
details because v is external. A contact is a perpendicular
pair of active rays occurring in disjoint bases. A blocker
at a slot is an active perpendicular neighbour occurring in
a basis disjoint from that slot's basis. Every active slot
has one by [056ac](056ac-directed-contacts.md). Call the
six bases outside the three pairs of x the outside bases.

A partner of x cannot have a blocker in one of the K
full bases. A disjoint such base already supplies its unique
contact to the originating base at x. Of the other outside
bases count the active slots. Each can be perpendicular
to at most one partner, by uniqueness of the common
perpendicular with x. Thus the number m of contacts satisfies

    m ≤ 15 + 3(9−k−K) + 2(k−3) = 36 − k − 3K.

At K positive this is strict. Indeed equality requires the
outside bases to be pairwise disjoint, all counted outside
slots to be blockers of partners and no duplicate witnesses
for a contact. Take a neighbour z of x in one of the K
full bases. If z is a partner, a blocker at the corresponding
pair would duplicate a contact inside the outside bases.
Otherwise z cannot touch a partner, as x, z and that partner
would form a basis. Nor can z touch a blocker of a partner
since that blocker and x would have two common perpendiculars.
Finally z cannot have a blocker in another of the K bases.
Suppose that base contains a neighbour t of x and a blocker
of z. The blocker must
equal t since otherwise x and that blocker are common
perpendiculars of z,t. But z perpendicular to t again
gives a basis at x. This leaves z without a blocker.

At K ≥ 2 the strict bound gives m ≤ 24 or 23 respectively.
Thus at least two of the three pairs of x have blockers on
both sides at both endpoints by
[056ae](056ae-blockers-on-both-sides.md) and
[056by §2](056by-six-pairs-in-two-planes.md). This is
impossible by the two semicircle estimates of
[056by3 §§2–3](056by3-horizontal-labels.md), exactly as
in 056bp7 §3. These estimates count full bases at x by K
and allow other labels perpendicular to x.

## 2. Equality at twenty active rays

Assume y in the theorem exists. It occurs in a full base H.
Indeed a pair with a different label z would give the square
x,v,z,y. Thus K = 1. Both y and the six partners of x are
private. A partner in another pair would have two distinct
common perpendiculars with v. In H the only neighbour of x
is y, and the other full bases miss the neighbourhood of x.

Suppose N ≤ 20. Both mates of y in H are distinct from the
six partners. Among the remaining N−9 active rays, each can
hit only one partner or y. These have to supply at least
one blocker at y and all the blockers of the partners.
Thus at most ten contacts use the pairs through x.
The outside bases have repetition excess 27−k−N, at
least one, so at most fourteen disjoint pairs. Indeed the
active slots of the nine bases number 27−k, all repeats
are in the outside bases, and their horizontal labels are
private. This gives m ≤ 24.

Again two repairs are impossible. The partners in at least
two pairs need blockers on both sides, requiring at least
ten distinct rays for the six partners. Thus N = 20.
Ten blockers supply the partners and one, called q, supplies
y. In two pairs each endpoint has two blockers, one on
each side. In the remaining pair each has just one. These
last two blockers have a common side since otherwise both
gaps there admit repairs. All these counts concern actual
rays, even when a blocker occurs more than once.

Every active ray in the outside bases other than y is now
perpendicular to exactly one of the six partners or y.
Call that ray its tag. The other five outside bases besides H
contain no neighbour of x, **even in an inactive slot**.
Indeed a horizontal label perpendicular to x would give
the unique contact to each pair of x, so its two endpoints
could not hit any partner. Nor could either hit y since that
endpoint and x would share y and the label as perpendiculars.

## 3. Five projection lines up to quarter turns

Orient every ray nonorthogonal to x towards x and project
onto x⊥. A ray with a tag projects onto the line perpendicular
to its tag in that plane. Use the line perpendicular to v
as reference. The other four residues modulo 90° come from
the three pairs of partners and the line perpendicular to y.
All five residues differ. Indeed the six partners form three
different orthogonal pairs. A coincidence with the residue
of y would make y a partner. A coincidence with the reference
would place v among the partners, or make y equal or
perpendicular to v.

Rank the residues from zero at the reference to four. A
direction has code i+5j where i is its rank and j is its
quadrant, counted from zero. Choose the positive second
axis along v. At the two pairs with both sides supplied,
all four directions occur. At the remaining pair choose
the sign of v so both blockers use the first two quadrants.
Indeed the side of a blocker oriented towards v is its
x sign, which equals its v sign when oriented towards x.
These ten different codes therefore identify the ten rays.
At y choose any of the four directions for q. The two
mates of y in H use opposite directions along q's line
since their projections are collinear and their dot product
is negative after projection. The other horizontal labels
use code 0 or 10.

Each of the five bases besides H and the x pairs uses
three directions with pairwise gaps strictly above 90°,
by subtracting their positive x components. Thus in
increasing residue order the quadrants are three consecutive
ones cyclically. Indeed two slots of one residue could
only have opposite directions, leaving no room for a third.
The missing quadrant gives the start of the order, with
strictly increasing residues needed across the next
two gaps.

A triple of directions determines at most one such base.
Normalize each representative to x coordinate one. The
positive lengths of the three projections have pairwise
products equal to minus the reciprocal cosines of their
separations. These determine the lengths.

## 4. Checking the five bases

The [checker](threefold_tags.cpp) places the k−3 bases
with other labels first, followed by the remaining full
bases in increasing order of their code triples. Assign
the possible rays to slots at y's residue. Require all
ten partner blockers and q to occur. Check for squares
and extra geometric bases.

Further active contacts can only run between the thirteen
rays with tags. List possibilities with projection separation
greater than 90° avoiding squares and new triangles. For
each independent choice covering the six outside bases,
test whether the choice avoids blocking both endpoints of
any x pair. If it does it extends over those three pairs.
Thus it needs a further contact among the chosen rays.

Branch on a shortest unmet list of options, excluding
earlier options on later branches, always avoiding squares
and new triangles. At a cover use
[squared-cosine intervals](../squared_intervals.hpp)
at depth one including the pole v. Run from this directory
with assertions enabled.

    g++ -std=c++17 -O3 -march=native threefold_tags.cpp -o /tmp/tags
    /tmp/tags

| k | Assignments | After graph checks | Searches | Nodes | Interval tests | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 458 | 336 | 328 | 9,557 | 3,360 | 0 |
| 6 | 96 | 96 | 96 | 15,407 | 7,896 | 0 |

This excludes equality and proves the theorem.
