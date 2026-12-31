# Other repeated rays at an ordinary forced one

Take ten listed orthogonal triples on distinct real rays in
dimension three. Require one selection in each and at most
one on every perpendicular pair. Suppose u must receive one
and belongs to exactly two triples, called wings. The other
eight triples are rows. Call the four wing mates of u simply
mates. Let n count the rays covered by the ten triples.

**Theorem.** Every ray belongs to at most **three** of
the ten triples. More precisely, for a ray x occurring in
r rows, let K count the rows missing x but containing a ray
perpendicular to x. Then

    2r ≤ 3(8−r−K).

If r = 3 and x is perpendicular to no mate, then K is two
or three and at least two distinct neighbours of x occur
in these K rows.

If the ten triples are exactly the geometric bases and a
threefold x is perpendicular to a mate v, then **K = 1**.
Its six partners in the rows through x are all private,
and x has just one other row neighbour y, also private.
At n = 25 there is additional rigidity. In the nine bases
missing v the only rays perpendicular to v are u, x and
one other covered ray. Of the rays nonorthogonal to v outside that wing,
every one except y is perpendicular to **one of the six
partners or y**. The ray y has just one neighbour among the
active rays outside its own row.

The arguments are by counting with earlier theorems as
input. No new enumeration is used.

## 1. Six partners and where their contacts go

Each mate is private. Otherwise it could be selected by
[027c](../zero-arcs/027c-nine-required.md) on the at most
eight triples missing it, giving u zero. The same argument
shows every repeated ray other than u is nonorthogonal to u.

At a slot a of a row F we need a **blocker** in the rows,
meaning a ray perpendicular to a with an occurrence in a
row disjoint from F. This is the row-contact observation
of [056bp6 §2](056bp6-two-wing-budgets.md). Here is a
direct argument for listed triples. At most one mate is
perpendicular to a by uniqueness of the common perpendicular
with u. If there is one, prescribe its opposite mate at
one, otherwise prescribe any mate at one. Use 027c omitting
that wing and F, and restore the wing. Now u is zero and
F must be missed.

If there is no blocker, select a and deselect every
perpendicular selection as in
[056ac §1](056ac-directed-contacts.md). The prescribed
mate stays selected, and the other wing cannot lose its
choice since that choice is also a mate. Any deselected
ray z in a row belongs only to rows also containing a.
Indeed if a row containing z misses a but meets F at w,
then a and w have common perpendicular z, putting z in F,
which was missed. A disjoint row containing z would supply
the missing blocker. Thus we would obtain a colouring
with u zero, proving the observation.

Let the 2r partners of x be the other slots of the rows
through x. These are all different. A blocker at such
a slot can occur disjointly only in one of the 8−r−K
rows containing neither x nor a neighbour of x. Indeed
the origin row has x. If a disjoint row contains a
neighbour z of x and a blocker of the partner a, then
the blocker must equal z, since otherwise the blocker
and x are common perpendiculars of a,z. But z equal to
the blocker gives the third ray of the origin row,
also impossible.

No one blocker serves two different partners since it
would be x. Counting slots proves the displayed inequality.
For r ≥ 4 we obtain K ≤ 1. Also x cannot be perpendicular
to a mate v. Otherwise omit the wing of v and try selecting
v. Failure is necessary, but at least four of the remaining
nine triples contain the same horizontal x, contrary to
[056bo](056bo-four-pairs.md).

If x is perpendicular to no mate and all the K rows
together use at most one neighbour of x, omit every row
through x. At r ≥ 2 use 027c selecting a common normal of
u and that neighbour, or any normal of u if there is none.
Now x can be added if needed. This contradiction proves
the claims for listed triples.

## 2. A threefold perpendicular to a mate

Assume henceforth geometric completeness, r = 3 and x ⟂ v
for a mate v. We have K ≤ 3 by §1. Also K ≥ 1 since the
x slot itself needs a blocker. Denote by J the six triples
other than the three rows through x and the wing of v.

Select v as pole and omit its wing. The union of the
remaining nine bases has exactly those geometric bases,
since v is private. Requiring all pairs at v but just
these nine bases must prevent v at one. By
[056by8](056by8-threefold-and-another-ray.md) and
[056am](056am-two-full-triples.md), exactly k = 5 or 6
bases have a horizontal, meaning a slot perpendicular to v.
The horizontal labels besides x are private in these nine
bases and include u. Removing the horizontals leaves k
pairs and F = 9−k full bases, with the remaining rays
called active.

The K rows are all full. Indeed a row away from x
containing both a neighbour of x and a neighbour of v
would give a square with x,v or have their common
perpendicular. The latter would make an extra basis
through v. The other wing cannot contain a neighbour
of x. Thus the number of full bases containing a
neighbour of x is exactly K.

Count m distinct contacts of active rays as in
[056ae](056ae-blockers-on-both-sides.md). A contact needs
occurrences in two disjoint bases. Among the six bases
in J there are at most fifteen. Between them and the
three pairs at x, none use one of the K rows by §1.
At each of the other J bases every active slot can hit
only one partner. Hence

    m ≤ 15 + 3(F−K) + 2(k−3) = 36 − k − 3K.

**The inequality is strict.** Otherwise all J bases are
pairwise disjoint and every active slot in J outside the
K rows is a blocker of a partner. There can be no duplicate
witnesses of a contact across this count. At some K row
take its neighbour y of x. If y itself is a partner, any
of its directed blockers at the pair through x would give
a duplicate contact witnessed also inside J. Such a blocker
exists by 056ae. If y is not a partner it cannot be
perpendicular to any partner, as that would put it in
a base through x. Nor can y be perpendicular to any active
slot outside the K rows in J, since such a slot and x
would be common perpendiculars of y and a partner.
Finally y cannot hit another K row by the same argument
as in §1. Indeed a hit there must be its neighbour z of x
and x,y,z would be another basis through x. This leaves
y without a directed active blocker, contrary to
056ac §1.

## 3. Using both sides

Let p count pairs at x where both partners have directed
blockers on both sides, in the sense of 056ae. We have
p ≥ 1. If p = 1 then two deficient pairs require
m ≥ 25 at k = 5 and m ≥ 27 at k = 6 by 056ae and
[056by §2](056by-six-pairs-in-two-planes.md).

Suppose K ≥ 2. The strict bound of §2 gives p ≥ 2.
Apply [056by3 §§2–3](056by3-horizontal-labels.md).
Divide the k−3 other pair labels into the two side counts
q⁺, q⁻ there, of sum at most k−3. We need

    K + p + 1 ≤ F + min(q⁺,q⁻).

At k = 6 this would give 5 ≤ 4. At k = 5 it forces
K = p = 2 and q⁺ = q⁻ = 1. The deficient pair then also
requires

    K + p + 2 ≤ F + max(q⁺,q⁻),

giving 6 ≤ 5. Thus K = 1.

The unique neighbour y in this one row is private.
Otherwise it would be one of the partners of x, so at
the row through x and y the x slot would have no disjoint
row blocker. No partner can occur elsewhere either, since
it would occur in a K row. This proves the claims of
privacy.

## 4. Twenty-five rays

The nine bases missing v cover 23 rays, losing just the
two mates of its wing. They have 23−(k−2) active rays.
After the six partners and three rays of the one K row
this leaves 16−k active rays to supply blockers. Each hits
at most one partner or y. At least one must hit y by
056ac §1, since y cannot hit a partner.

There are at most thirteen disjoint pairs of bases within
J. Indeed the only repetition outside J among the nine
bases is x, and J has repetition excess two. Therefore

    m ≤ 13 + 15−k.

In particular p ≥ 2. At least ten blockers at the six
partners are required, two at each leaf of the good pairs
and one at the others. Thus k = 5 and all 16−k remaining
active rays are needed, ten at the partners
and one at y. This proves the stated rigidity.
