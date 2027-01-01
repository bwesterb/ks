# Swapping a leaf at a completely blocked basis

Use the coplanar leaves d₁,d₂,d₃ of
[101n](101n-a-unique-hexagon.md), their unit normal e,
and the same quartic P. Take a family of distinct real
rays with **all geometric bases level**, so each basis
has P sum zero. Assume e and the leaves are members.
Use every perpendicularity.

After selecting the leaves, a blocked ray is perpendicular
to a leaf and an available ray is outside both groups.
Call a basis avoiding the leaves residual. Suppose at least
one residual basis H is completely blocked. By 101n, σ < 0
and the other residual requirements are pairs forming a
matching, and full triangles of available rays. This is
the remaining star alternative in
[101o](101o-stars-need-a-blocked-basis.md) through thirty.

**Hand theorem.** Write H = (h₁,h₂,h₃) with hᵢ perpendicular
to dᵢ. Choose unit signs so e = a₁h₁ + a₂h₂ + a₃h₃ with
all aᵢ positive. Choose i with aᵢ least. Replace dᵢ by

* the slot of label i in **each** completely blocked basis,
* the horizontal mᵢ perpendicular to dᵢ and e if present.

Together with the other two leaves this gives an independent
set. It still meets every previously met basis apart from
the dᵢ bases avoiding the new selections. It meets every
completely blocked basis. **No slot of a remaining pair is
blocked by the new selections.** Also no full triangle can
lose all three of its slots.

This holds at any order without multiplicity assumptions.
The assertion about the pair slots is the main point.
It uses the level condition in a single pair basis at a time.

## 1. Contacts with the fixed horizontal

In this section use unit leaves. A pair avoiding e has
a label j given by the leaf blocking its third slot.
Let u be a unit endpoint. With distinct i,j,k put

    x = dⱼ·u,     y = dᵢ·u,     z = dₖ·u,
    p = dⱼ·dᵢ,    q = dᵢ·dₖ,    r = dⱼ·dₖ.

The level equation is [101n §2](101n-a-unique-hexagon.md#2-a-repeated-endpoint-forces-a-continuation),

    (1−2x²)yz + x(pz+ry) − pr = 0.                              (1)

Suppose u is perpendicular to mᵢ. Then x = py and z = qy.
With s = y², (1) becomes

    q s (1+p²−2p²s) − pr(1−s) = 0.

This is impossible since 0 < s < 1 and pqr < 0.
At label i itself the common perpendicular of u,dᵢ must
be mᵢ, so that pair basis is already met if mᵢ is selected.
Every horizontal pair through e avoids contacts with mᵢ,
as the horizontal perpendicular to mᵢ is dᵢ.

This proves the assertion for mᵢ at **every** label i.

## 2. A discriminant for the other contacts

The nonzero height of each hᵢ follows from the equations
for completely blocked bases in 101n. In H coordinates
order the labels i,j,k as 1,2,3 and write e = (a,b,c),
all positive. Put A = a², B = b², C = c². Choose the leaf
representatives by normalising

    d₁ = (0,c,−b),    d₂ = (−c,0,a),    d₃ = (b,−a,0).

If u is perpendicular to h₁, it is proportional to (0,1,t)
with both displayed nonzero slots, since h₂ and h₃ are
blocked. For a pair of label 2, restore unit normalisations
and insert these vectors in (1). Multiplying by

    (a²+c²) √(b²+c²) √(a²+b²) (1+t²)² / a

gives

    c[(2A−1)t²−1] + 2Abt = 0.                                   (2)

The discriminant divided by four is

    A²B + (2A−1)C = (1−A)[A²−(1−A)C].

In particular **a contact with a pair of label 2 requires
C ≤ A²/(1−A)**. When A is least, C ≥ A and A ≤ 1/3,
so this cannot hold. Interchange labels 2,3 to rule out
the other label as well.

At its own label a contact would require h₁ as the third
slot of the pair. But h₁ already occurs in H and in the
level basis through d₁, even if the latter basis is
absent from the family. It can occur in at most two level
bases by 101n §1, since it is neither e nor a leaf.
Finally a horizontal perpendicular to h₁ is d₁, which
does not occur in a remaining pair.

There is at most one more completely blocked basis,
the reflection across the horizontal plane. The squared
heights agree label by label, so the same proof applies.

More generally, order the squared heights increasingly.
The middle slot can touch a pair at a different label only
at the **largest** label, since the middle height is less
than 1/2. If the largest height D is less than
(3−√5)/2 then **none of the three slots** can touch any
pair. Indeed every height is then at least 1−2D > D²/(1−D).

## 3. Independence and surviving triangles

Use the unnormalised horizontal vector mᵢ = hᵢ−aᵢ e.
The two possible completely blocked slots of label i are

    hᵢ⁺ = mᵢ + aᵢ e,         hᵢ⁻ = mᵢ − aᵢ e.

Their product is 1−2aᵢ² > 0. Both have positive product
with mᵢ, and none of these three rays is perpendicular to
either remaining leaf. All three are in dᵢ⊥. By the
completely blocked basis calculation of 101n §1, three
such coplanar choices with positive product of overlaps
cannot block an orthogonal triple avoiding them. Fewer
than three choices clearly cannot either. This completes
the theorem.

## 4. A small-order consequence

Let n count covered available rays before the swap, L the
number of dᵢ bases avoiding the new selections, and J = 1
if mᵢ is the blocker in a residual pair basis, zero otherwise.
Assume **no full triangle** contains a slot perpendicular to
any new selection. If the family is uncolourable, then

    n + 2L − 2J ≥ 10.                                             (3)

Indeed the only old pair lost is the one through mᵢ if
present. Its endpoints occur in no other pair, and by
hypothesis in no full triangle. Keep all other available
rays and add the two mates of dᵢ from each of the L bases.
These added rays are compatible with both remaining leaves
since a common perpendicular of two leaves would be e,
and a dᵢ basis through e contains mᵢ. They are compatible
with all new selections by uniqueness of the common
perpendicular with dᵢ.

The L new required pairs are disjoint from one another and
from all old pairs. Whenever one of the new vertices
completes an old pair, use the resulting full triangle in
place of that old pair. Every remaining requirement is now
either a triangle or an edge of a matching. An independent
transversal would extend the swap to a colouring, setting
all other slots to zero. Apply
[101i §4](101i-four-diagonals.md#4-a-graph-lemma-on-available-rays)
to obtain (3). At equality at least four required pairs must
remain after the conversions. The geometric argument up to
this last graph lemma is by hand.
