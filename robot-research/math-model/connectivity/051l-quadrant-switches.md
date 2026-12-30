# Switching one projection class at a time

**Hand theorem.** Take distinct real rays in dimension three, with
all their perpendicular pairs and bases. Suppose v cannot receive
zero. This includes every ray in a KS set. Write H for the rays
perpendicular to v, called horizontal, and A for all other rays
except v. Call a base entirely in A untouched. Write t for the
number of untouched bases and d(x) for the number containing x.

* For **five** untouched bases at least **thirteen distinct rays**
  occur in them. At most two of these rays occur twice, none more
  often. Each repeated ray requires its own pair of perpendicular
  horizontals, both of degree at least four.
* For **t ≥ 6**, at most one ray occurs in t−3 untouched bases,
  and none occurs more often.
* If h in H has no perpendicular mate in H, then **at most t−4
  untouched bases** contain a neighbour of h. For a perpendicular
  pair h,h′ in H the two corresponding counts differ by at most
  t−4.

The stronger inequality (2) below includes the bound t ≥ 4 of
[round 22](../../notebook/22-colouring-rules.md), the equality
configuration of [024d](../single-centre/024d-five-untouched.md)
and the multiplicity constraint from
[rule V](../../notebook/23-sharper-rules.md). It requires only
failure at v = 0. No upper bound on the number of rays is assumed.

## 1. Four choices giving v zero

Use v as the vertical axis and represent each x in A as (bₓ,1)
for a nonzero planar vector bₓ. Let θₓ be its directed azimuth.
If x and y are perpendicular then bₓ·bᵧ = −1, so their smaller
angular separation is strictly larger than 90°.

Group A as follows. A member of A has at most one neighbour in H.
For each perpendicular pair h,h′ in H take as one group all their
neighbours in A. For each unpaired h take all its neighbours in A
as a group. Give every remaining active ray its own group. Ignore
empty groups. Within a group all angles agree modulo 90°, since
the neighbours of h project onto the line perpendicular to h.
An untouched base has at most one member of a given group. Indeed,
perpendicular planar directions cannot have dot product −1. Two
perpendicular rays projecting onto the same line have a horizontal
common perpendicular, so their base would be touched.

We may perturb the azimuths by an arbitrary sufficiently small
rotation **independently for each group**. Keep just the conditions
that perpendicular active rays are separated by more than 90°,
and angles within a group have their prescribed differences. This
is possible by strictness and finiteness. All groups can thus
be made distinct modulo 90°. These perturbed angles are used only
to construct colourings. No perturbation of a ray configuration
is asserted.

Divide the circle into four consecutive open quadrants numbered
modulo four, using boundaries away from all angles. Give x its
quadrant number k(x). For any fixed j we can select all active x
with k(x) = j. These are independent. The selection extends with
v zero to meet **all bases other than the untouched ones**.

Indeed for each h in H the neighbours in A have a common parity
of k. If j has this parity give h zero, and otherwise give it one.
Perpendicular horizontals have opposite parities. Empty sides can
be assigned the needed parity arbitrarily subject to this rule.
Any base with h and two active rays has their directions opposite,
so the two active rays take both quadrant numbers of the parity
at h. This proves the extension claim. Only the proper colouring
of active edges, the parities and these opposite directions matter.

## 2. A local count at every group

Write mⱼ for the number of untouched bases missing quadrant j.
Each untouched base uses three distinct quadrants. The extension
argument gives

    mⱼ ≥ 1,                  Σ mⱼ = t.                              (1)

For one group G let wⱼ be the sum of d(x) over its rays of colour
j, measured just before sweeping a quadrant boundary through G.
At the crossing, every number in G changes by −1 modulo four,
and no other number changes. Thus after the crossing the misses
are mⱼ + wⱼ − wⱼ₊₁. Apply (1) before and after the crossing to get

    t−4 ≥ Σ (wⱼ₊₁ − wⱼ)₊ = ½ Σ |wⱼ₊₁ − wⱼ|.                      (2)

The right side is invariant under cyclic relabelling. In particular
it is at least the range max wⱼ − min wⱼ and at least

    |(w₀+w₂) − (w₁+w₃)|.

For an unpaired h this last quantity counts all untouched bases
meeting its neighbours. For a paired h it gives the absolute
difference of the two counts. This proves the last assertion of
the theorem.

There is also a useful non-geometric version. For a paired group
put a = w₀+w₂, b = w₁+w₃ and let p and q be the largest individual
d(x) on those sides, using zero on an empty side. Then

    t ≥ 4 + max(|a−b|, 2p−a, 2q−b).                                (3)

For instance the maximum of w₀,w₂ is at least p, so their
difference in absolute value is at least 2p−a. Formula (3) uses
only base incidences and horizontal contacts.

## 3. Equality in the multiplicity bound

Each group has Σ wⱼ ≤ t. If d(x) ≥ t−3, the quadrant of x has
weight at least t−3, and all other quadrants have weight at least
one by (2). Consequently d(x) = t−3. This group meets every
untouched base and has weights

    (t−3, 1, 1, 1)

up to cyclic order. All four entries come from individual rays,
since the first is exhausted by x. The group must come from a
perpendicular pair of horizontals. Both horizontals have at least
two neighbours in A, as well as v and each other.

At t ≥ 6, two such high-multiplicity rays would have to belong to
different groups. Every untouched base through the first ray would
have to meet the second group. Yet for each of the two horizontals
of that group the first ray has at most one common perpendicular
with it. Thus there are at most two such bases, contradicting
t−3 ≥ 3.

At t = 5, every repeated ray gives one of these groups, with
weights (2,1,1,1). Three repeated rays would give three groups,
each meeting every untouched base. Here the **original** angles
of the groups are distinct modulo 90°, since the corresponding
pairs of horizontal rays are distinct. With three given angles
modulo 90° there are at most four possible untouched bases. To
see this, fix the missing quadrant. The three occupied quadrants
are consecutive, and the residues modulo 90° must occur in strictly
increasing order along them by the strict angular separation.
This fixes the directed planar unit vectors e₁,e₂,e₃. Writing
bᵢ = ρᵢeᵢ, their three pair products are fixed by

    ρᵢρⱼ = −1/(eᵢ·eⱼ).

The positive lengths are therefore determined. There is at most
one base per missing quadrant. This contradiction proves the
bound of two repeated rays, hence at least 15−2 = 13 distinct
rays. The same calculation for t = 4, when every contributing
group has weights (1,1,1,1), gives the four rotations in 024d.

For t = 5 the full list of possible positive group weights follows
immediately from (2). Up to cyclic rotation they are

    (1,0,0,0),  (1,1,0,0),  (1,1,1,0),  (1,1,1,1),  (2,1,1,1).

## 4. A path between missed bases

A second necessary condition keeps track of which bases miss a
quadrant. Fix two consecutive numbers j,j+1. Make one vertex per
group. For every perpendicular pair x,y in A of colours j,j+1,
respectively, draw an arrow from the group of x to the group of y.
All these arrows strictly increase the residue of the angle
modulo 90°, as in 051k. For an edge in an untouched base, add
the reverse arrow as well.

**There must be a directed path**, possibly of length zero, from
the group of some j ray in a base missing j+1 to the group of
some j+1 ray in a base missing j.

Otherwise mark all groups reachable from the first collection.
In marked groups use the selection for j of §1, and in unmarked
groups use that for j+1. The horizontal extension works group by
group. A conflicting active pair would give an arrow from a
marked group to an unmarked one. A base containing both colours
has its two candidate groups marked alike by the two arrows, so
exactly one candidate is selected. A base missing either colour
also has its unique candidate selected by construction. This
would give v zero.
