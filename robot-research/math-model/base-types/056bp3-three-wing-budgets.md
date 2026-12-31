# Counting contacts when a threefold is forced to one

Assume ten geometric bases on distinct real rays in dimension
three force u to one. Impose every perpendicular pair. Suppose
u belongs to three bases, called wings. Call the seven other
bases rows. A wing has two mates of u. An anchor is a contact
between a mate and a row slot. Count E contacts between pairs
of disjoint rows and A anchors. Ignore contacts to u itself.

**Theorem, computer-assisted.**

    11 ≤ A ≤ 18,     E ≤ 19,     A + 2E ≥ 42.

The six mates determine twelve directed projection positions
as in [056bp](056bp-four-wings.md). **At most one position
can be missing if A + E ≤ 32**, in particular if A ≤ 13.

The bounds still hold after retaining any subset of the
contacts for which the formal slot problem at u zero is
impossible. In that problem choose one mate per wing and
one slot per row, requiring only that no retained contact
is selected at both ends. Even for a repeated ray each
occurrence counts separately.

## 1. Six possible poles

By [056bp2](056bp2-central-row.md) every basis has a
private slot, the original formal problem is impossible
and every row slot needs at least two distinct blockers
even with discards. Counting at the 21 row slots gives
A + 2E ≥ 42. Every row slot needs a row contact, as it
can be anchored at only one mate. Two different mates
would share it and u as common perpendiculars.

At mate v let d(v) count the retained anchors. Then
1 ≤ d(v) ≤ 4. For the lower bound omit its wing, give
u zero by [057c](../type-costs/057c-one-and-two-terminal-table.md)
and restore v if there is no retained anchor there. For
the upper bound omit that wing and try selecting v on the
other nine bases. This is impossible. By
[056am](056am-two-full-triples.md) at most six bases meet
the plane perpendicular to v. These include the other two
wings and all rows with an anchor at v.

Orient anchored slots towards u. Each projects onto the line
of the opposite mate in its wing. Its u component cannot
vanish, since the opposite mate occurs only in that wing.
As in 056bp §4, a row containing an anchor has no slot
perpendicular to u. Projecting such a row gives three
directions with consecutive gaps strictly between 90°
and 180°. Different anchors in it use different wings.

Each wing gives four possible directed positions. At most
four rows can have all three slots anchored. Indeed order
the wing directions modulo 90°, and mark one of the four
quadrants as missed, keeping every direction off a boundary.
In the next three quadrants the residues must be strictly
increasing. The resulting three directions determine the row
uniquely by the product equations of 056bp §4. Hence A ≤ 18.

## 2. Two missing directions

Fix a pole v at a mate and let w be the other mate of its
wing. Choose v in that wing. Remove u from the other two
wings and remove exactly the d(v) slots anchored at v. This
impossible formal problem on nine bases has 2+d(v) binary
pairs. Its remaining contact count m satisfies

    m ≤ A + E − 2d(v) − d(w).                                   (1)

Indeed all anchors in the omitted wing disappear, as does
at least one row contact per removed slot. None of those
contacts can join two slots anchored at v, since together
they would form another geometric basis through the private
mate v.

Use the two-repair inequality of
[056ae](056ae-blockers-on-both-sides.md), strengthened
at six pairs by [056by §2](056by-six-pairs-in-two-planes.md).
The formal version follows as in 056bp §5. With discards
a zero-height slot at v may remain. Such a slot is allowed
by [056bj §2](056bj-nine-base-cost.md). The repairs used
here are at the two remaining wings and every retained
blocker there is of positive height at v, since it has a
different anchor. The same zero-height convention applies
to table 5 at six pairs. That table uses the same closed
height domains, and repairs are on pairs with positive
heights and blockers.

A missing directed position gives a repair at that wing.
Indeed all retained blockers at the corresponding mate,
oriented towards v, have a common sign of their u coordinate.
Given two positions missing at different wings, take v
at either mate of the third wing. Given two missing in the
same wing, one is missing at each of its two mates. In
either other wing one of the two pole choices places those
deficiencies on opposite sides, since the two retained
directions at the deficient wing are perpendicular. Thus
two repairs are available as in 056bp §2.

| d(v) | Pairs | Minimum m | Minimum m + 2d(v) |
|---:|---:|---:|---:|
| 1 | 3 | 29 | 31 |
| 2 | 4 | 27 | 31 |
| 3 | 5 | 25 | 31 |
| 4 | 6 | 27 | 35 |

By (1) this gives A + E ≥ 32. Since E ≤ 21, we have
A ≥ 11. When fewer than two positions are missing, A ≥ 11
is immediate.

In fact two missing positions give **A + E ≥ 33**.
If at least one wing has all four positions, use it for the
pole in the argument above, giving d(w) ≥ 2. If all three
wings have missing positions, take any w with d(w) ≥ 2.
Such a w exists since A ≥ 11, and using its opposite mate
as pole leaves two deficient wings.

## 3. Excluding twenty row contacts

Suppose E ≥ 20, so among the seven rows there is at most
one sharing pair. By 056bp2 there is no triple assembled
across three pairwise disjoint rows.

With one sharing pair [057e](../frame-cliques/057e-seven-dense-frames.md)
gives the sole possible contact pattern. It leaves a slot
of a sharing row without row contacts. This contradicts §1.
For disjoint rows [057f](../frame-cliques/057f-almost-all-contacts.md)
gives at most twenty contacts and two patterns at equality.
The first again has an unused slot in its last row.

For the other pattern use the unique realisation of
[057h](../frame-cliques/057h-two-missing-contacts.md), case 2.
Write P for the common perpendiculars of two different old
rays, excluding the old rays themselves. Here the 21 rays
of the seven rows are called old. Every wing mate with
d ≥ 2 belongs to P.

Run the [checker](anchor_cap.py) from this directory. It
imports the exact cubic field arithmetic and coordinates of
[057h](../frame-cliques/near_exact.py) with argument 2.

    python3 -B anchor_cap.py 2

There are 83 members of P. Of these 81 are perpendicular
to two old rays each, and two are perpendicular to three
each. The latter two touch a common old ray, so cannot
both be mates of u.

If no wing has both mates in P, at most one wing supplies
four anchors. Each other wing supplies at most three,
contradicting A ≥ 11.

Otherwise try a perpendicular pair v,w in P without a common
old neighbour. Each such pair determines u. There are 13
pairs, of which nine have no other member of P perpendicular
to u, three have one and one has two. For every such other
member, its mate in the plane perpendicular to u has **no**
old neighbour. Thus by §1 none can be used. The first
wing supplies at most five anchors and the other two at
most two each. This also contradicts A ≥ 11.
