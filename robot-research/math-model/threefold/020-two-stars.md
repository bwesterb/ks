# Two disjoint threefold stars require 36 extra pairs and a centre-to-leaf edge

Suppose eleven required triples cover 29 real rays. Let v and w each
belong to three triples, with no triple containing both. The six triples
constitute two disjoint stars and the other five are loose, since all
four excess incidences are accounted for. Leaves are the six other rays
of each star. Extra edges are orthogonal pairs in no required triple.

**Necessary condition for uncolourability.** The centres are not
perpendicular. Exactly one centre, say v, is perpendicular to a leaf of
the other star. Let m and t count the loose bases touched by an extra
edge from v and w respectively. Let j count edges between the two leaf
sets. Only the following possibilities survive. E is the total number
of extra edges, including the centre-to-leaf edge.

| m | t | j | E | upper bound for charge at maximum E |
|---|---|---|---|---:|
| 1 | 2 | 4 | 39 | 1.00462860 |
| 2 | 2 | 3 | 36 | 1.00058221 |
| 2 | 2 | 4 | 36 or 37 | 1.00583021 |

Thus at least nine of the ten pairs of loose bases are joined, and
in the first two cases all ten. The table gives necessary conditions
only. This partially answers the question on threefold rays in the
[third handoff](../../for-math-model/003-third-batch.md). Stars
meeting in a base, and configurations with just one threefold ray, are
outside this result.

## Why a perfect matching of leaves is impossible

A ray outside a star is perpendicular to at most one leaf, since two
leaves span the plane perpendicular to the centre. Thus the cross edges
between leaf sets are a matching. For perpendicular centres there are
none. In coordinates v and w along the first two axes, the product of
the third coordinates would have to vanish, identifying a leaf with
the opposite centre.

For nonperpendicular centres put b=|v·w| with unit representatives,
so 0<b<1. Use orthonormal coordinates in the two leaf planes with
common first axis along their intersection. Choose signs so the matrix
of inner products between the two coordinate frames is L=diag(1,b).
Let R be the quarter-turn in plane coordinates. Both sets of six leaf
lines are invariant under R by their pairing into bases.

If all leaves were matched, the second set would be RL applied to the
first, since a line perpendicular to a given leaf in the other plane
is determined. Thus the first set would be invariant under both R
and L⁻¹RL, hence under R⁻¹L⁻¹RL = diag(1/b,b). Every projective line
other than the two axes has an infinite orbit under this diagonal
map, by scaling slopes by b². This contradicts a set of six. So j ≤ 5.

Any leaf perpendicular to the opposite centre is a common normal of
v and w. There is at most one such leaf in the union. If it occurs,
its base and every base of the opposite star already have a cross
edge involving v. Two disjoint bases cannot have two cross
edges by [019](../four-bases/019-no-four.md). Hence both leaves in
its base are unavailable for the leaf matching, and j ≤ 4.

## The count

Use F and P from 019. Count each loose base at most once per centre.
A loose base touching v has no further edge into that star. Otherwise
it sends at most three edges, all to leaves. Thus the two leaf degree
sums are at most

    a = 15−3m+j,       b' = 15−3t+j+δ,

where δ=1 for the edge from v to a leaf of w, zero otherwise.
The loose degree sum is at most

    c = 20 + (15−2m) + (15−2t).

The 20 comes from ten possible cross edges among loose bases counted
twice. Let α,β count edges from each centre into the opposite star.
Then the total charge is at most

    F(3,m+α) + F(3,t+β) + P(6,a) + P(6,b') + P(15,c).

The [checker](check.py) enumerates m,t from zero to five and the
following three cases with the indicated range of j.

| kind | (α,β,δ) | j | maximum |
|---|---|---|---:|
| No centre meets the other star | (0,0,0) | 0–5 | 0.99413260 |
| Centres perpendicular | (1,1,0) | 0 | 0.99413260 |
| v meets a leaf of w | (1,0,1) | 0–4 | 1.00583021 |

The best excluded value in the last case is 0.99938060. The other
three values are the table at the start. In the last case

    E ≤ 10 + (15−2m) + (15−2t) + j + 1.

With m,t,j fixed the centre degrees are fixed, so every edge below
this upper bound removes two private degree units from the summed
allowances. Each such unit saves at least 0.002624 from P. This gives
the stated E column. The arithmetic uses the elementary shared bound
of 011 and the private increments, without the refined three-blocker
bound or any previous search result.
