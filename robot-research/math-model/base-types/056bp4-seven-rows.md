# Seven rows outside three wings need twelve to fourteen anchors

Use ten geometric bases on distinct real rays in dimension
three with every perpendicular pair imposed. Suppose u
belongs to three bases and must receive one. As in
[056bp3](056bp3-three-wing-budgets.md), call the three bases
through u wings and the remaining seven bases rows. A mate
is one of the other six rays of the wings. An anchor joins a
mate to a perpendicular slot in a row.

At u zero choose one mate per wing and one slot per row.
Require that no retained contact between disjoint original
bases is selected at both ends. Even repeated rays have
separate slots. The full formal problem is impossible by
[056bp2](056bp2-central-row.md).

**Theorem, computer-assisted.** Keep any inclusion-minimal
set of contacts still preventing this selection. If A counts
its anchors and E its contacts between rows, then

    12 ≤ A ≤ 14,    42 ≤ A + 2E,    E ≤ 19.

Both new bounds on A use minimality. The lower bound
therefore holds also before thinning. In particular
if two or more of the twelve directed positions of 056bp3
are missing, then **A = 14 and E = 19**, by 056bp3.

## 1. Directions and frequencies

Use the twelve positions of 056bp3. Orient each anchored
slot towards u. Its projection lies on the line of the
other mate of its wing. Order the three residues modulo 90°
and code the directions modulo twelve by increasing order.
A quarter turn adds three. One can interpolate the codes
strictly increasingly between positions, commuting with
quarter turns. No equal spacing of the actual angles is
assumed.

The wing of a code a is numbered i = a mod 3. Its mate
at the anchor is v = 2i + (⌊a/3⌋ mod 2), with direction i+3
for even v and i for odd v. Each row has at most one anchor
per wing and no slot can have two. A row with any anchor
uses three directions having consecutive gaps strictly
between 90° and 180°. Each row is described by the sorted
list of its anchor codes, giving 41 possibilities including
the empty list. A three-code list cannot repeat by 056bp3.

Let d(v) count the anchors at mate v. By 056bp3,

    1 ≤ d(v) ≤ 4.

For each wing separately, let nⱼ be the number of anchors
at its j-th direction in cyclic order for j modulo four.
We also use

    Σⱼ max(0, nⱼ − nⱼ₊₁) ≤ 3.                                 (1)

Here is a justification of [051l §2](../connectivity/051l-quadrant-switches.md)
on the thinned problem. Give each slot a direction in the
plane perpendicular to u by orienting it towards u and
projecting, with any orientation if horizontal. All edges
within the seven rows and retained between them have angular
separation strictly above 90° unless an end is horizontal.

Two horizontal slots in the rows cannot be perpendicular,
as this would give a wing with a repeated mate. The
neighbours of a horizontal slot all project perpendicular
to it. They cannot be anchored by uniqueness of the common
perpendicular with u. A slot can see only one horizontal
ray, so perturb the neighbours' projected directions away
from that ray by arbitrarily small amounts to make all
the separations strict. Use one orientation per actual
horizontal ray for this step. Only the abstract angles are
perturbed.

Now perturb all unanchored slots independently and each
wing's four directions as a group to give distinct residues
modulo 90°. Choose one open quadrant avoiding boundaries at
all slots. Its slots are independent and cannot block both
mates at a wing. Thus at least one row misses it. Among four
consecutive quadrants the four miss counts are positive and
sum to seven. Rotate their boundaries just across one wing
group. The changes in miss counts are the cyclic differences
of the nⱼ. Both before and after the crossing only three
misses above the mandatory ones are available, proving (1).

## 2. Contact bounds

The degree D(y) of a row slot y counts retained contacts,
including its anchor if present. By 056bp2 every D is at
least two, so each slot needs a row contact. An unanchored
slot cannot have all its contacts to slots anchored at the
same mate v. Choose v on the other eight bases after omitting
its wing and this row, using
[027c](../zero-arcs/027c-nine-required.md). This gives u zero.
Restore v at its wing and the specified slot in the omitted
row in the formal problem.

Use also the following bounds.

| Situation | Upper bound |
|---|---:|
| Any slot | D(y) ≤ 6 |
| Contact between rows | D(y) + D(z) ≤ 8 |
| Anchor at v | D(y) + d(v) ≤ 7 |
| Two slots in one row, at least one anchored | D(y) + D(z) ≤ 7 |

For the first two bounds take a wing other than any supplying
an actual anchor at the indicated slots, including discarded
anchors. Select one of its mates as pole and omit that wing.
On the remaining nine bases this is impossible, since u
would necessarily be zero. The slots are nonorthogonal to
the pole. Apply the quadrant and octant arguments of
[056by4 §4](056by4-five-pairs-on-two-labels.md). The bases
at the far ends of the contacts at each slot are distinct,
and in the second bound the two sets have no intersection.
Indeed an intersection would give a common neighbour and
a triangle across disjoint bases, impossible by 056bp2.
This argument uses the original nine bases even when a slot
would be removed on selecting the pole.

For an anchor at v take the pole in a different wing. In
the octant argument v counts the other remaining wing
through u as well as its d(v) contacts. A common neighbour
would again give a triangle, or a row slot equal to u.
This gives the third bound.

For the last bound let y be anchored at v. Choose v as
pole and omit its wing. Now y is the horizontal label for
the pair containing z. Use [056by3 §1](056by3-horizontal-labels.md)
to count the union of bases containing a neighbour of
either y or z. These include the row, the D(y)−1 bases of
the remaining contacts at y and the D(z) at z, all distinct.
There can be at most seven.

## 3. Side requirements at the six poles

Fix a mate v, choose it and omit its wing. Write w for its
opposite mate. Remove u from both remaining wings and the
d(v) slots anchored at v. This leaves 2+d(v) binary pairs
as in 056bp3 §2. The number of remaining contacts is

    A − d(v) − d(w) + Eᵥ,

where Eᵥ counts contacts between rows avoiding all slots
anchored at v.

At a binary pair, a side lacks support if at least one of
its endpoints has no remaining blocker on that side. The
sides refer to the normal to the pair, with rays oriented
towards v. Each unsupported side admits a repair as in
[056ae](056ae-blockers-on-both-sides.md). For one repair or
two repairs the necessary numbers of contacts are

| d(v) | One | Two |
|---:|---:|---:|
| 1 | 17 | 29 |
| 2 | 15 | 27 |
| 3 | 13 | 25 |
| 4 | 11 | 27 |

Use 056bp3 §2, including the stronger two-repair inequality
at six pairs. Three different pairs with a repair each
are impossible. The estimates allow zero-height slots in
rows where the horizontal was retained. The blockers at
the pairs in the wings have positive height by 056bp3.
For a row pair with removed slot x every blocker has positive
height too. Otherwise it would be the common perpendicular
x of the endpoint and v, impossible across disjoint bases.

At a remaining wing one missing direction gives a repair.
Two such deficiencies in a wing can give both repairs if
their single occupied directions have opposite signs of
dot product with v. In particular if two different wings
are deficient, neither can have both endpoints deficient.
Use a pole in the third wing giving opposite signs and
apply the three-addition argument of [056bp §2](056bp-four-wings.md).
The two gaps at one wing are disjoint and there are no
contacts between wings.

For row pairs the signs have a short description. Write
the row as (x,y,z), with x anchored at v. Consider a
blocker t at y. Write t = αx + βz with unit representatives
oriented towards u. Both coefficients are nonzero since
the contact is between disjoint bases. Then

    sign((t·v)(t·x)) = sign(v·z) sign(αβ).

The sign on the left indicates the side of the repair
test. Call t inside if αβ is positive, outside otherwise.
Inside means both coefficients are positive by orientation.
A wing blocker is horizontal so is outside. For other
blockers write [p,q] for the sign of the projected
determinant about u. Then

    sign(αβ) = [x,t] [t,z].

The sign of v·z is known from the cyclic order in the row
and the quarter turn between x's projection and v. Apply
the same tests exchanging y and z.

At a partial graph use an upper bound on Eᵥ. Count all
still possible and present contacts avoiding the removed
slots. Also bound E by nineteen and by the number present
plus the number of unfilled row pairs still allowing a
contact. Subtract from this latter bound on E at least
one contact per removed slot, or its already present row
contact count if larger. These losses are disjoint since
two slots anchored at v cannot be in contact.

This bounds the number of affordable repairs. Once as
many different pairs are already deficient, no further
pair may lose support. If at most one repair is affordable
the opposite side of the deficient pair also needs support.
Use necessary supporters as branching options. If just
one contact can supply a side, impose the inside or outside
test in the projection and sign calculations.

Finally apply the conditional deletion test of 056bp §5.
Erase all anchors at two or three specified codes of the
remaining wings, at distinct mates. If two erasures concern
the same wing require opposite signs towards v. Each such
erasure gives a repair even if the code was already missing.
If there are three repairs, or two and the updated contact
upper bound falls below the table, some choice with v must
work after the erasures. Require a witness avoiding all
present row contacts which failed the original wing test
and works after these erasures. A choice meeting the original
wing test cannot survive the eventual row contacts.

## 4. Row contacts

For a row with two anchors, write a,b for their codes in
the order with 3 < b−a < 6, adding twelve to b if needed.
The third projection belongs to (b+3,a+9). With only a
given put the other two slots in (a+3,a+6) and (a+6,a+9)
in cyclic order. With no anchors impose no initial
direction conditions.

Here are the additional tests for a contact i,j between rows.

* Reject a triangle since it would be another geometric
  basis, excluded by 056bp2. A square needs an identification
  of opposite slots. Such an identification requires
  overlapping possible directions and no contact already
  joining the rows of the two slots. This test permits extra
  identifications.
* If both rows have anchors use the projection tests of
  [056by7 §3](056by7-frame-signs.md) about u. Enumerate
  positions as twelve points and twelve intervening open
  gaps. Every pair of slots in one row and the contact
  i,j must allow separation above 90°. Determinant signs
  are fixed except in the same or opposite open gaps.
  Require the signs from the three-edge paths across the
  contact, and those from the two-dimensional expansions
  at either end. A negative inferred dot product requires
  separation above 90°. At each row keep a common allowed
  position triple for all its incident contacts.
* Also use three-edge paths across known edges on partial
  graphs. On the path a,i,j,b with i,j oriented towards u
  with positive height, nonzero [a,j],[i,b] imply
  S(a,b) = [a,j][i,b], using the notation of 056by7.
  A forced negative sign is incompatible with projections
  that cannot be obtuse.
* For a blocker with a required inside or outside status,
  restrict its directions using the determinant test in
  §3. Only nonzero determinants are possible. Even a
  horizontal blocker has angular separation at least 90°
  from its endpoint. The same weak inequality applies
  between the slots of a row without anchors.

There is one further restriction between fully anchored
rows. Their four possible code lists are

    (a, a+4, a+8) modulo twelve,    0 ≤ a < 4.

They are quarter-turn copies of one another about u by
uniqueness in 056bp3. A contact across two copies cannot
use equal residues. A quarter turn would give separation
90°, a half turn would give a triangle with the common
mate. For different residues compare their original
separation in one copy to the separation after rotating the
other slot. Orthogonality in both cases requires equality
of the cosines of those angles because the vertical and
horizontal lengths are unchanged. The only possible original
separation strictly between 90° and 180° is **135°**, with
the rotation a quarter turn in one direction. At most one
pair of residues in a fully anchored row has that separation.
Thus every contact between fully anchored rows uses the same
two residues.

## 5. Search and check

Try multisets of seven row descriptions. Quotient by cyclic
renumbering and reflection of the twelve positions. For a row
with no anchors all six contacts to other rows are mandatory,
two at each slot. Fix its slot order by first use when
listing the other rows in order. There are fifteen partitions
of those six rows into the required three pairs.

For each of the 3⁷ choices on the rows, check whether it
extends to the wings. This fails precisely when both mates
in some wing are blocked. A choice which fails in exactly
one wing, with exactly one slot selected at a particular
mate there, can witness necessity of the corresponding
anchor. Such a witness must stay available for every anchor.

Every choice extending to the wings must be cut by a contact
between rows. Branch on a shortest remaining list of contacts
cutting a choice or meeting a degree or side requirement.
Exclude earlier alternatives on later branches. Only add
a contact which cuts a previously uncut choice. For every
added contact keep such a choice avoiding every other
contact. These witness tests use inclusion-minimality.

Apply the sign equations of 056by7 incrementally. Orient
wing mates as in §1. The frames consisting of even mate,
odd mate and u have negative determinant. Every row with
an anchor has orientation known from the cyclic order of
its projections. The relevant row to mate signs follow
from the projected angles when determined. For a blocker
forced inside, set both coordinate signs positive. For
one forced outside require opposite signs.

When a path rule needs two distinct rays use that test
only when the identification is impossible. Wing mates and
u cannot occur in rows. Slots in one row, in contacting
rows, or with disjoint projection ranges are distinct. At
a cover recompute the sign equations with these distinctions
and propagate signs in orthants as in 056by7 §4. Finally
use [squared-cosine intervals](../squared_intervals.hpp)
at depth one on all 28 formal vertices including u. These
interval tests allow coincident nonadjacent lines.

Run the [program](three_wing_slots.cpp), including the
[sign tests](three_wing_signs.hpp), from this directory
with assertions enabled and GCC with C++17.

    g++ -std=c++17 -O3 -march=native three_wing_slots.cpp -o /tmp/wings3
    /tmp/wings3 11 11
    /tmp/wings3 15 18

The first two optional arguments give the inclusive range
of A. The next two can restrict to an inclusive interval
of representative indices starting at one for each A.
Here are the full counts. The first column after A counts
multisets with mate upper bounds and no repeated three-code
list. Representatives also pass the frequency, repair and
symmetry tests. Searches count those reaching the root.
Only the final column counts survivors.

| A | Multisets | Representatives | Searches | Nodes | Interval tests | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 11 | 9,018,372 | 389 | 389 | 120,368,219 | 0 | 0 |
| 15 | 2,085,120 | 27,625 | 17,529 | 23,027,648 | 1 | 0 |
| 16 | 435,960 | 8,656 | 5,883 | 3,267,133 | 0 | 0 |
| 17 | 45,576 | 1,431 | 1,136 | 217,315 | 0 | 0 |
| 18 | 1,928 | 92 | 92 | 5,656 | 0 | 0 |

The first run took about 8½ minutes on one core here and
the second about 97 seconds.
