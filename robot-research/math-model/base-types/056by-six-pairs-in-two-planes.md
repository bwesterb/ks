# Six binary pairs in two planes always extend

Use real rays in dimension three, all perpendicular pairs and at
most nine listed orthogonal triples. Additional unlisted triples
are allowed. The following consequences of earlier arc estimates
have no bound on the number of rays.

**Theorem.** If the nine triples forbid selecting a ray x,
then any two distinct rays perpendicular to x have total
multiplicity at most **five** in the triples.

In particular any two distinct rays A,B with at least six
occurrences between them can be given zero simultaneously.
Choose their common perpendicular x, apply the theorem and
select x. This also applies when x is external.

Indeed [027c](../zero-arcs/027c-nine-required.md) requires all
nine triples, distinct and missing x. Triples containing a ray
perpendicular to x are called pair contexts, and that ray their
label. By [056am](056am-two-full-triples.md) there are at most
six pair contexts. By [056bo](056bo-four-pairs.md) each label
accounts for at most three. It remains to exclude three with
label A, three with label B, and three full triples.

## 1. Count contacts

Call the two slots besides the label the endpoints of a pair.
They are active, meaning nonorthogonal to x. Pair contexts have
disjoint endpoint sets since an endpoint determines its label
as the common perpendicular with x.

Count m distinct contacts as in
[056ae](056ae-blockers-on-both-sides.md). These are perpendicular
active rays with occurrences in disjoint listed triples. At most
three contacts need two full triples to witness them, and at most
eighteen can use one full and one pair context. Indeed disjoint
orthogonal triples have at most one contact.

Contacts between pair contexts join opposite labels. Each endpoint
can hit at most one endpoint at the other label, by uniqueness of
the common perpendicular. The graph on six pairs is a forest.
To see this, orient a hypothetical cycle cyclically and take in
each pair the endpoint used on the outgoing contact. Project it
orthogonally to the next pair's plane. Its projection is nonzero
since it has nonzero x coordinate, and must lie along the next
outgoing endpoint by perpendicularity to the incoming one. The
x coordinate stays fixed while the norm strictly decreases, since
the two planes intersect only at the line x, which is absent.
Returning to the original line with its x coordinate fixed is
impossible. Thus

    m ≤ 3 + 18 + 5 = 26.

## 2. At most one pair can lack a side

At a given pair a blocker of an endpoint is an active perpendicular
ray occurring in a triple disjoint from this pair's triple.
Orient active rays towards x. Call a pair exceptional if either
endpoint lacks blockers on one side of the plane of the pair.

Two exceptional pairs would give

    3L + 5B − 7P ≤ m C + E/2

with the constants of
[056al §4](056al-splitting-repeated-slots.md), using B here for
the arc constant. At m = 26 the left side minus the right side,
doubled, is 16,147,342. Run `python3 -B slot_arcs.py` for the
integer checks on the widths.

For clarity, this estimate works even with repeated active rays
and counts **distinct** contacts. Use the preliminary selection
and the two repairs of 056ae §3 on rays, one repair at a deficient
endpoint in each marked pair. Its winner argument needs only that
all contexts be met and no contact have both ends selected.
Any contact with a ray newly added to a missed pair involves
a blocker at that pair, by the disjointness argument there.
This also holds for a clash of two additions since an endpoint
occurs in only one pair context. Use the widths of 056al §4
instead of the monotone widths. Its inequality (2) pays for a
clash of an addition and an original selection within the same
single-contact bound. Its interval midpoint estimate pays at
most E/2 extra for the one possible contact of two additions.
The proof of those two estimates depends only on the two heights
and separation. Thus the same union bound charges three full
triples, five pair misses after the two half-gap repairs, and
m contacts, as claimed.

## 3. Each label needs an exception

Suppose all three pairs at A have blockers on both sides at
both endpoints. Choose unit A,B with p = A·B ≥ 0. Put

    U = B − pA.

Reorient each blocker y at A to satisfy y·A > 0. This is possible
since a perpendicular neighbour in the plane of the pair would
be its mate, whose occurrences cannot be disjoint from the pair.
The projection of y to that plane A⊥ lies on the line of the mate.
In its original orientation towards x it projected along the
mate directed towards x, because x lies in A⊥. Thus blockers on
both sides give **both directions** along this mate line after
reorientation.

We require all twelve directions on the six endpoint lines in A⊥.
Exactly six lie in the open semicircle U·y > 0, since its boundary
is the line of x. None can come from an endpoint at B. Indeed
such a blocker satisfies U·y = −p A·y ≤ 0. Thus the three full
triples must supply all six.

In a full triple two blockers directed towards A project to
directions separated by more than 90°. Their projected dot
product is the negative product of their positive A coordinates.
So at most two of the six directions can be supplied per triple.
Equality everywhere would require a partition into three pairs
with all separations strictly greater than 90°.

Measure angles from the start of the open semicircle. The six
directions consist of three angles

    0 < α₁ < α₂ < α₃ < 90°

and their translates by 90°, one such pair from each orthogonal
pair of endpoints. The direction at α₃ is within 90° of **every**
direction on this list. Thus the partition is impossible.

We need an exception at A and by symmetry one at B. This
contradicts §2 and proves the theorem.
