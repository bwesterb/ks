# Four of five disjoint bowtie centres cannot all be forced

Take five distinct pairwise nonorthogonal real rays
p₀,…,p₄ in dimension three. Through each pᵢ list two
orthogonal triples called its wings. All twenty other
rays, called mates, are distinct and different from
the five centres. Require exactly one selection in
each of these ten triples and at most one on every
perpendicular pair. There are no other requirements.

**Theorem, by hand.** At most three centres are forced
to one. In fact at least two different centres can
each be omitted by a colouring retaining at least
three of the other four centres.

**Consequence, using earlier bounds.** A colourable
geometric system on at most 25 real rays forcing four
ones needs **at least eleven bases**. See §4.

## 1. Moving from one centre to its mates

Selecting all five centres is a colouring. Put an
arrow i → j when some mate of pᵢ is perpendicular to
pⱼ. There is at most one arrow on each unordered pair
since two would give two common perpendiculars.

Suppose four of the centres, say p₁,…,p₄, cannot be
omitted while retaining at least three others.
Call them fixed. At each fixed centre i, both mates of
some wing must supply arrows. Otherwise choose a mate
in each wing perpendicular to none of the other centres
and replace pᵢ by these two mates. Mates in different
wings at i are mutually compatible, since in the plane
normal to pᵢ a given ray has just one perpendicular.

When a wing at i supplies arrows to j and k from its
two different mates, the orthogonal projections of pⱼ
and pₖ on pᵢ⊥ are perpendicular. For any nonzero
representatives this says

    (pⱼ · pₖ)(pᵢ · pᵢ) = (pⱼ · pᵢ)(pᵢ · pₖ).                    (1)

In particular the absolute overlap, computed with unit
representatives, is strictly smaller on jk than on
ij or ik.

Write dᵢ for the number of arrows leaving i and a for
the number entering 0. The four fixed centres have at
least eight arrows in total, of which at most six join
two of them. Consequently

    a ≥ 2,      Σ_{i=1}^4 (dᵢ−2) ≤ a−2,       d₀ ≤ 4−a ≤ 2.

Thus at least two of the centres pointing to 0 have
exactly two outgoing arrows.

## 2. Moving from two centres at once

Fix any such i. In the wing supplying both arrows let
m be the mate perpendicular to p₀. Remove p₀ and pᵢ
and select m. It has no conflict with the other three
centres or with any mate at 0. Indeed if it were
perpendicular to such a mate it would have to be
the opposite mate in the same wing at 0.

If one wing at 0 supplies no arrow and the other has
an available mate, we can finish the colouring.
Take that available mate. Choose a compatible mate
in the second wing at i, then a mate compatible with
that choice in the arrow-free wing at 0. Both choices
work since a ray outside a triple cannot be
perpendicular to two of its slots.

Thus d₀ = 2. In particular there are ten arrows, one
per unordered pair, and every dᵢ equals two. If the
two arrows at 0 come from different mates in the same
wing, apply (1) at the source of the arrow on a pair
of least absolute overlap. The other arrow at that
source gives a still smaller overlap. This is impossible.

It remains that the arrows at 0 come from different
wings. Let u,v be the two opposite mates in these wings,
one in each. They are available with the other three
centres and compatible with m. Thus **each mate of
the second wing at i is perpendicular to one of u,v**,
since otherwise we could finish the colouring with u,v.
Each of u,v can block just one mate there. So (1) holds
with centre pᵢ and endpoints u,v for **both** i pointing
to 0.

## 3. Five directions in coordinates

Number the targets of 0 so 1 points to 2. Number the
remaining two so 1 points to 3. Since every vertex has
two outgoing arrows, their lists are necessarily

    0 → 1,2     1 → 2,3     2 → 3,4     3 → 4,0     4 → 0,1.

Label u,v so they are the directions of the projections
of p₁,p₂ respectively onto p₀⊥. Take representatives

    p₀ = (0,0,1),     u = (1,0,0),     v = (1,t,0),      t > 0,
    p₁ = (1,0,z₁),    p₂ = (1,t,z₂),
    pᵢ = (1,tᵢ,zᵢ)    for i = 3,4.

Indeed u and v are distinct nonperpendicular rays since
they belong to different wings. By (1) at 3 and 4 with
endpoints u,v both p₃,p₄ have nonzero first coordinate.
All zᵢ are nonzero since the centres are nonorthogonal.
The same identities give

    zᵢ² = tᵢ(t−tᵢ),         0 < tᵢ < t     for i = 3,4.

Use (1) with the actual outgoing targets at 4 and 3.

    z₁(1+t₄²) = z₄,         z₄(1+t₃²) = z₃(1+t₃t₄).

Take z₁ positive by reflection. Then z₄ is positive and
z₃ > z₁, since (1+t₄²)(1+t₃²) > 1+t₃t₄.
At 1, equation (1) now says

    (z₂−z₁)(z₃−z₁) + t t₃ (1+z₁²) = 0.

In particular z₂ < 0 since t t₃ > z₃² > z₁(z₃−z₁).
The two perpendicular vectors

    (−t,1,0),         (−z₂,−t z₂,1+t²)

span p₂⊥. Both p₃ and p₄ have negative dot product
with the first and positive dot product with the second.
Their projections there cannot be perpendicular. This
contradicts (1) at 2 and proves the theorem.

## 4. Ten geometric bases

Use all geometric bases and perpendicularities now.
Any nine bases allow any one prescribed zero by
[057c](../type-costs/057c-one-and-two-terminal-table.md).
Suppose there are ten and four forced ones.
Every neighbour of a forced one occurs at most once.
Otherwise selecting that neighbour leaves at most eight
bases to meet by
[027c](../zero-arcs/027c-nine-required.md).

A forced one cannot occur just once. Its two mates
would be private too. Omitting that basis leaves nine
geometric bases on at most 22 rays. By
[056bz](../base-types/056bz-nine-on-twenty-two.md)
we could meet them while selecting one of the two mates.
Nor can a forced one occur more than twice, by
[056bp5](../base-types/056bp5-two-wings-at-most.md).
An uncovered ray could simply be switched off.

The four forced ones and their sixteen private mates
therefore use twenty rays. The last two bases are
disjoint from these twenty. They must share a ray to
fit in 25, and share only one. That fifth centre is
nonorthogonal to all four forced ones as it occurs
twice. Thus the theorem applies.

## 5. Arbitrarily many wings

The same conclusion holds when each centre has **any
positive number of wings**. Keep the assumptions of
private mates, distinct rays and pairwise nonorthogonal
centres. In particular there is no upper bound on the
size of the system in this version. We give the extra
switching argument.

The proof of §1 is unchanged. For the simultaneous move
of §2, select m and remove the two centres as there.
All other wings at i are free of arrows. At 0 there
are at most two arrows. A completely blocked wing at
0 gives the same contradiction using least overlap.
Assume then every wing at 0 has at least one available
mate. We need to choose compatible mates in the two
planes, omitting the wing already handled by m.

Let g be a unit ray representative along the line of
intersection of these planes. Take unit vectors e and e′
perpendicular to g in p₀⊥ and pᵢ⊥ respectively. Choose
their signs so that

    c = e · e′ ∈ (0,1).

Here c is the absolute overlap of p₀,pᵢ. Write the mates
as e+s g in one plane and e′+s g in the other, up to scale.
The only ray along g is m, so after omitting its wing
all the slopes s are finite and nonzero. Opposite mates
in the same wing have slopes s and −1/s. Two mates in
different planes conflict exactly when their slopes
multiply to −c.

Link the wings by all such conflicts. Each slot is
in at most one link, giving components of degree at
most two. These components are paths, allowing isolated
vertices. Indeed, along consecutive links one can select
the linked mate at the first wing, then at each new
wing take the mate opposite the incoming link. Each
step replaces s by s/c. A cycle, including two parallel
links, would have to return to the same slope.

A path with at most one prescribed mate can be filled
by starting there and extending in both directions.
Thus both arrows at 0 must be used at different wings,
leaving u,v prescribed as in §2. This applies to every
i pointing to 0 since all ten arrows must now occur.
Failure requires u,v on the same path. If their distance
is ℓ ≥ 2, propagation from u can fail at v only when

    s(u) s(v) = −c^ℓ ∈ (−1,0).

Thus orienting these mates to have positive first
coordinate in the frame e,g also gives them positive
mutual dot product. Their slopes straddle zero, so e,
the direction of projection of pᵢ onto p₀⊥, lies
strictly between them on the shorter arc.

Use the numbering and coordinates of §3. Since this
shorter-arc condition holds at i = 3 and 4 we can again
take pᵢ = (1,tᵢ,zᵢ) with 0 < tᵢ < t. Do not assume the
quadratic formula for zᵢ² in §3. Equation (1) at 4 and
3 with their actual targets still gives

    z₃ > z₁ > 0,         z₄ > z₁.

At 1 it gives z₂ < z₁. This suffices for the contradiction
at 2. Indeed the dot products with the second vector
in §3 are

    (1+t²)zᵢ − (1+t tᵢ)z₂ > 0,        i = 3,4,

because zᵢ > 0, zᵢ > z₂ and t > tᵢ. Both dot products
with the first are still negative.

The same counting and path argument for **four** centres
shows at most two can be fixed. Three fixed ones would
use all six arrows, two each, each pointing to the fourth.
That centre has no outgoing arrow so a simultaneous move
works. With **three** centres every centre can be omitted.
A fixed one would need two arrows, leaving at most one
between the other two, so again the simultaneous move
works.
