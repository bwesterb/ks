# Nine geometric bases forbidding a ray at one need 23 covered rays

Let R be the union of exactly nine geometric bases of real
rays in dimension three. Impose these bases and every
perpendicular pair. Take any ray x, possibly external, and
impose every perpendicularity at x without adding bases.

**Theorem, computer-assisted.** If x cannot be selected,
then **|R| ≥ 23**. Equivalently, on at most 22 rays we can
give zero simultaneously to every ray lying in a prescribed
plane.

Suppose otherwise. Use [056bm](056bm-external-zero.md) to
reduce to 22 rays with x external and at least eighteen
active rays, meaning nonorthogonal to x. Put H = R ∩ x⊥,
h = |H| and write k for its total basis multiplicity.
Deleting the members of H gives k pair contexts and 9−k
full bases. A pair's label is its deleted member of H.

We have h ≤ 4 and k ≥ 5 by 056bm and
[056bn](056bn-four-pair-cost.md). Also k ≤ 6 and every label
occurs at most three times by [056am](056am-two-full-triples.md)
and [056bo](056bo-four-pairs.md). By
[056bq §1](056bq-ten-forcing-one.md) h = 4 is impossible.
[056by](056by-six-pairs-in-two-planes.md) excludes h = 2,
k = 6. Thus three cases remain.

### Consequence for deleting bases

In a real KS family with all T geometric bases required,
remove T−9 bases. Suppose one can choose a private slot
in each removed basis so the choices are pairwise
nonorthogonal. If the remaining bases cover at most
22 rays, then **the neighbours of these choices in the
remaining union span dimension three**.

Indeed each removed basis lost a private slot, so the nine
remaining bases are exactly the geometric ones on their
union. If the neighbours lay in a plane, give them all
zero by the theorem. Restore the chosen private slot in
each missed basis and give all other lost rays zero.

In particular, at twelve bases on 29 rays, if three
bases have at least seven private slots in total then
any pairwise nonorthogonal choice of one private cubic
source per base has three linearly independent targets
in the remaining nine bases. This removes the residual
multiplicity restriction from 056bn §4.

## 1. Two repairs are too many

With the exception of the three-label case at k = 5, use
an upper bound of **one** on the number of deficient pairs,
meaning pairs with an endpoint missing blockers on one side.
The numerical step is in 056ae and [056by §2](056by-six-pairs-in-two-planes.md).
Two such pairs would require at least 25 contacts at k = 5
and at least 27 at k = 6. Here is why the geometry rules
these counts out.

Thin the extra pairs between active rays to a minimal set
preserving impossibility. Count distinct contacts m as in
056ae, each requiring occurrences in disjoint listed bases.
There are 9−k full contexts and k pair contexts. Write q for
the repetition excess of the active rays. The cases are

| h | k | Active rays | q | Upper bound on m |
|---:|---:|---:|---:|---:|
| 2 | 5 | 20 | 2 | 24 |
| 3 | 6 | 19 | 2 | 26 |

In both cases a contact between pair contexts must join
different labels. Among two groups of sizes p,p′ there
are at most p+p′−1 such contacts, by 056by §1. Indeed
the endpoint argument there applies to any two groups.
Consequently

    m + duplicate witnesses ≤ (h−1)k − binomial(h,2)
                             + k(9−k) + binomial(9−k,2) = 30,

where a witness is a pair of disjoint bases containing the
endpoints, one in each. Duplicate witnesses count all witnesses
after the first for each contact. Each witness uses one base
pair, with no ambiguity. In particular two distinct endpoints
cannot share repeated witnesses among pair contexts, since an
active ray belongs to at most one pair context.

Each repeated active ray of multiplicity r needs a retained
extra neighbour. Indeed every occurrence needs a directed
blocker by the omission argument of 056ae. With q = 2 there
is at most one other repeated active ray. If this were the sole
available mate with another occurrence, take the base containing
both. It gives no blocker outside that base. A retained extra
pair of multiplicities r,s has rs witnesses, all disjoint base
pairs by geometric completeness. Thus duplicates cost at least
q = 2, using rs−1 ≥ (r−1)+(s−1).

Also at least q base pairs with at least one full base intersect,
saving another two units. No pair of bases shares more than one
ray. This proves m ≤ 26 as required for h = 3.

For h = 2 and k = 5 there is a group at a label A of size
three by 056bo. If any full base contains one of its six
endpoints then this base cannot witness a contact at **any**
of the three pairs. Indeed the endpoint is perpendicular
to no other pair of the group, and its two mates in the full
base already have it as their unique neighbour among the six.
Thus besides its intersection at least two further base pairs
are unavailable. This suffices.

Suppose then that no full base meets those six endpoints.
Say a full base is complete if it witnesses a contact at
each of the three pairs. Each incomplete base loses at
least one unit. Distinct complete bases are disjoint, and
among any three there are two with no contact. Among four
there are at least two such missing contacts. Thus at least
two units are always lost in addition to the intersections.

To verify these assertions orient the full slots towards A.
A complete base uses all three slots to witness contacts, one
at each slot by uniqueness of the common perpendicular with A.
A slot perpendicular to A itself would equal the mate from
the pair, which is excluded. Its projection into A⊥ lies
along a member of its pair. As in 056bo, use 90° as angle
unit and denote the three distinct angular residues of the
pairs by 0 ≤ α₀ < α₁ < α₂ < 1. In a projected full base
all three gaps in cyclic order are greater than one hence
less than two. So the directions must be

    α₀+j,   α₁+j+1,   α₂+j+2     modulo four.

Indeed only one direction fits per quadrant. Along the
three occupied consecutive quadrants the residues must
increase strictly. The projected directions determine the
full base uniquely. Scaling each slot to unit A coordinate,
the three pairwise products of projected lengths follow
from the three inner products being zero. Thus possible
complete bases are the four quarter rotations of any one
of them, with no common rays because the directed projected
sets are disjoint.

Two complete bases related by a half turn have no contact.
For slots from different residues the dot product after
that turn becomes twice the product of their A coordinates,
nonzero. For the same residue both slots are perpendicular
to the same pair endpoint. A contact would give a geometric
base containing that endpoint and two full slots. This is
a full base meeting the six endpoints, contrary to assumption.
There is an opposite pair among any three rotations, and
two opposite pairs among all four. This proves the claimed
additional losses and m ≤ 24.

## 2. Two bounds in a frame

For each active ray v let r(v) be its basis multiplicity.
Call two rays mates if they share a basis and extra neighbours
if perpendicular without being mates. Define

    K(v) = Σ_mates w of v (r(w)−1)
           + Σ_retained extra neighbours w r(w).

Count mates in H too. Keep extra pairs only between active
rays. We use

    r(v) + K(v) ≤ 7,
    K(v) + K(w) ≤ 8           for a retained extra pair vw.

Indeed r(v)+K(v) counts bases through v or containing one
of its retained neighbours. Every basis away from v contains
at most one such neighbour by uniqueness of the common
perpendicular.

For the first bound take v vertical. Orient all other rays
nonorthogonal to v towards it and project onto v⊥, including x.
Use the four-quadrant assignment of
[051l §1](../connectivity/051l-quadrant-switches.md).
Select all rays in one open quadrant avoiding boundaries.
This meets every basis touching v or one of its perpendicular
neighbours after choosing colours in v⊥. Include all actual
neighbours in this argument. If only one basis remains, its
three angular gaps lie strictly between 90° and 180°.
At least one of its three directions lies strictly within
90° of the direction of x. Choose the quadrant to include
both, rotating slightly to miss all boundaries. This selects
x as required. Thus at least two bases must remain even
with the actual neighbours, proving the first inequality.

For the second bound take frame axes v,w and their common
perpendicular. The latter is absent since vw is extra and
the system includes all geometric bases on R. As in
[056ar §1](056ar-transferring-nine-bases.md), the sets of
bases counted at v,w intersect precisely in the bases
through either. Thus K(v)+K(w) counts their union. An
intersection away from v,w would require either the absent
common perpendicular or a square.

Choose signs making x lie in the closed positive octant.
Both its v and w coordinates are nonzero. Select every
nonaxis ray in that octant, including x. They are independent
since each has at least two positive coordinates. Every
basis touching a coordinate plane is met, by the
[frame lemma](../../notebook/23-sharper-rules.md). Indeed a
basis through an axis has an eligible slot among the other
two since the frame itself is absent. For a nonaxis slot on
a coordinate plane either it lies in the projective octant
or its mate directions project there on the plane. In the
latter case at least one mate also has its remaining coordinate
of the required sign. Thus at least one basis must miss
the planes, proving the bound.

### Signs at the three labels

With three labels take the three projected lines of the binary
endpoints in x⊥. Orient every active endpoint towards x. In a
pair their projected directions are opposite. Choose the positive
direction of line zero to agree with the first endpoint of
the first pair, whose label is zero. Orient the other two lines
to have nonnegative dot product with that direction. There
are at most 2ᵏ choices to consider for the remaining signs.
Use one bit per remaining pair and one for the sign of the
dot product between lines one and two. A zero dot product
can use either sign.

Perpendicular endpoints from different pairs must have
**negative** projected dot product since their x components
are positive. Keep the bit patterns permitting this at each
such edge. Discard possible edges permitting none of the
remaining patterns.

## 3. Finite check

Use the search of 056bn on the actual active vertices, with
the low-pair bound of §1 and the local bounds of §2. For
each active ray reserve the mate terms of K and charge its
extra terms as they are chosen. If any occurrence needs
a blocker and has no possible repeated mate outside that
base, reserve one additional unit until an extra neighbour
is chosen. Apply both bounds also when testing each possible
future extra. These are necessary conditions since all
remaining terms have nonnegative cost.

The [row operations](watch.hpp) keep the same transversals.
Store the still unhit rows at each depth. For each chosen
edge cache one row it hits alone. If this witness becomes
invalid, check all rows through the edge before rejecting
the branch.

The symmetry check in 028b uses involutions and requires the
lexicographically largest image of the final edge indicator
vector. In each involution list the exchanged edge pairs
(i,j), i < j, in increasing order of i. If the first
currently unequal selected pair favours j, some as yet free
i in the prefix up to this pair must be used. This allows
either an earlier improvement or equality at this pair.
Add that necessary choice to the branching lists. As in 056bj
only actual transversal rows test minimality.

In this directory run `python3 -B last22.py` with assertions
enabled. The [driver](last22.py) adds
[these tests](frame_cut.hpp) to a temporary copy of the
056bn checker.

| h | k | Bare graphs | Search nodes | Covers | After minimality | Interval tests |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 5 | 9 | 90,372,227 | 245,091 | 244,975 | 46,818 |
| 3 | 5 | 28 | 1,135,820,555 | 11,711,660 | 11,539,743 | 5,074,930 |
| 3 | 6 | 8 | 164,858,271 | 157,810 | 157,790 | 62,398 |

No obstruction survives.
