# A contact budget after discarding redundant constraints

Consider a ray-critical KS family of 29 or 30 distinct real rays in
dimension three with exactly twelve geometric bases. Impose all
perpendicular pairs and all geometric bases. Take a ray X occurring
three times and assume each basis through it contains at most one
ordinary ray, meaning one of multiplicity two. Use
[056v](056v-two-nonorthogonal-high-stars.md) and
[056z](056z-an-extra-pair-of-three-and-two.md). Every ray other
than X is private or ordinary. All ordinary neighbours of X are
mates. Let H count them and put q = 34−n−H, the number of active
ordinary rays. We treat 1 ≤ q ≤ 4 here.

Prescribe X at one and consider the nine bases away from it. Delete
the inactive choices, the rays perpendicular to X. There are b
pair contexts with two active choices and 9−b full contexts, with
2 ≤ b ≤ 4 by [056v §1](056v-two-nonorthogonal-high-stars.md).
Retain all within-base constraints but allow discarding **any**
extra active pairs, provided the retained set F still rules out
a selection meeting every context. For example take a minimal F
as in [056bd](056bd-an-ordinary-mate-is-needed.md).

**Theorem, using earlier computer-assisted bounds.** A contact
joins two active choices perpendicular by a retained constraint
that occur in disjoint bases of the nine. Count each contact once.
The number m of contacts satisfies the following bounds.

| q | Upper bound on m | Lower bound on geometric U |
|---:|:---|:---|
| 1 | 27 at b = 3, 26 at b = 4 | 7 |
| 2 | 30−b | b+2 |
| 3 | 30−b | b+1 |
| 4 | 29−b | b, or b+1 except for a matching |

Here U counts disjoint pairs of the nine bases with **no** actual
geometric contact between their active slots, even before discarding
constraints. The matching refers to the graph on the nine bases
with sharing pairs as edges.

For an active choice u in a pair context A count its **directed
degree** as the number of distinct retained perpendicular partners
with an occurrence in a basis disjoint from A. All these degrees
are positive. **At most one pair context has an endpoint of directed
degree one**, even with the discards. Thus the low pair conclusion
of [056ac](056ac-directed-contacts.md) survives minimisation.
This is useful because discarding even one extra pair can change
which endpoints have degree one.

## 1. Geometric misses

Write G for the number of disjoint pairs of the nine with no
geometric contact, active or otherwise. For a pair context
A = (h,u,v) with inactive h let l(A) count the occurrences among
the nine of extra neighbours of h other than X. They are all
active and in full contexts. Indeed the b inactive slots are
distinct and pairwise nonperpendicular. Each active ray has
at most one neighbour perpendicular to X. Consequently, as in
[056ab §1](056ab-one-low-pair.md),

    U ≥ G + Σ l(A).                                                (1)

The contacts counted on the right involve disjoint bases. An
intersection of two bases at the ends of an extra pair would
complete a common basis. Contacts between disjoint bases are
unique.

Mark the z pair contexts with l(A) = 0. At each, the only
possible side ray at h is X. Thus at least two of the geometric
misses counted by G are incident to A, by
[Rule B](../../notebook/23-sharper-rules.md). All bases through X
already touch h. This gives G ≥ z and where z is one or two gives
G ≥ z+1.

Two more facts about marked contexts will be useful.

* If h is ordinary, A has an active ordinary slot. Otherwise
  h would have no extra neighbour and just one mate of multiplicity
  at least two, namely X. This contradicts 056v §1.
* If h is private its only extra neighbour is X. There are at most
  two such h by [058 §4](../neighbourhood-types/058-deleting-a-closed-neighbourhood.md),
  and at most one if H > 0.

Each active ordinary ray can occur in at most one pair context.
In particular z ≤ 2 at q = 4, since H ≤ 1 then.

Join two of the nine bases if they share a ray. This is a forest
with q edges, by girth at least five. On any seven of the nine
with no orthogonal triple assembled across three pairwise disjoint
bases we use [057n](../frame-cliques/057n-five-further-bases.md).
At least two of the pairs must either share a ray or be counted
by G. For q ≤ 2 this applies to **every** seven. Such an assembled
triple would be a further basis among the nine. Each ray in it
must occur twice among the nine, once in that basis and once in
a supplying basis. This requires three active ordinary rays.
For q = 3,4 an assembled triple requires a degree-three vertex
of the forest and all three of its neighbours among the supplying
bases. The degree-three vertex itself could be omitted.

### Two active ordinary rays

With q = 2, one always has G ≥ 2. Delete one endpoint of each
sharing edge so that no such edge remains, deleting an arbitrary
additional vertex if necessary to leave seven.

If z = 1 and G = 2, the graph of sharing pairs and geometric misses
has four edges and a vertex of degree at least two. Delete that
vertex and a vertex covering a remaining edge if needed. At most
one edge survives, contradicting 057n. If z = 2 and G = 3, at
least one marked context has ordinary h, since H ≥ 2. Its two
geometric misses and its sharing pair give degree at least three
in the graph with five edges. Again two deletions leave at most
one edge.

If z ≥ 3 there are at least two marked contexts with ordinary h.
There can be at most two of these by q = 2, hence z = 3. Delete
those two contexts. At least three geometric misses are incident
to them, and the remaining seven have no sharing pair, giving
at least two further geometric misses. In all cases G ≥ z+2.
Now (1) gives U ≥ b+2.

### Three or four active ordinary rays

For q = 3 and z = 0, delete two leaves on distinct edges. At
most one sharing pair remains. Any degree-three vertex lost a
supplying neighbour, so 057n gives G ≥ 1. For z = 1,2 we already
have G ≥ z+1. If z ≥ 3, at least two marked contexts with ordinary
h exist. Here H ≤ 2, so z = 3. Delete the two such contexts,
removing at least two different sharing edges. Neither deleted
context can itself be the basis of an assembled triple as it has
an inactive slot. The remaining seven have at most one sharing
pair, so at least one geometric miss survives. At least three
others involved the deleted contexts. This gives G ≥ z+1 in
every case.

For q = 4 we obtain U ≥ b directly. For the improvement outside
a matching only z = 0 remains. If the maximum degree is two,
delete a vertex of degree two and an endpoint of a remaining
edge. With a degree-three vertex delete it and one of its
neighbours. In either case at most one sharing pair remains and
no triple can be assembled across three disjoint remaining
bases. Thus G ≥ 1.

### One active ordinary ray

Here H = 3, hence b = 3 or 4. Deleting a basis through the
sole active ordinary ray w leaves eight disjoint bases with no
assembled triple. By [057k](../frame-cliques/057k-eight-frames-and-four-more.md)
there are at least four geometric misses among them. Three h are
ordinary and at least two of those give l ≥ 1. If one of the
three gives l = 0, its basis contains w. Delete that basis to
count the four misses. Two further misses involve the deleted
basis, so U ≥ 8. Otherwise U ≥ 4+3 = 7.

## 2. Pricing the contacts

Let M count incidences of active ordinary rays with retained extra
pairs. Let L be the sum of r(u)r(v) over discarded active extra
pairs uv, with r giving multiplicity. We have

    m + M + U + L ≤ 36−q.                                          (2)

Indeed q pairs of bases intersect. Each active extra pair
represents r(u)r(v) different pairs of disjoint bases uniquely.
For retained edges this pays the contact plus the ordinary
incidences, since r(u)r(v) ≥ 1+(r(u)−1)+(r(v)−1). Discarded
edges account for L. Any remaining contact between ordinary
mates uses at least one further pair of bases.

An ordinary ray on a leaf edge needs a retained active extra
neighbour, as in [056ba §1](056ba-isolated-threefold.md). Omit
its other occurrence and use [027c](../zero-arcs/027c-nine-required.md)
on the remaining eight bases with X prescribed. If the omitted
basis is missed, select the ray and erase any active private
choices in the leaf. This would work in the absence of the
required extra neighbour. Thus M ≥ 1 for q = 1 and M ≥ 2
otherwise, with M ≥ 4 for four matching edges. These bounds
and (2) prove the upper bounds except for q = 1, b = 4.

In that case suppose m ≥ 27. Equality forces M = 1, U = 7 and
L = 0. If w occurs in a pair context, its only extra contact
among the active rays is its only side ray at that basis. No
other ordinary active ray exists and any inactive neighbour
is its mate there. Rule B gives two geometric misses involving
that basis. Together with four after deleting it and the
contributions of at least two ordinary h this gives U ≥ 8.

If w occurs in two full contexts, these are among the five
untouched bases at X. By
[051l §3](../connectivity/051l-quadrant-switches.md), the group
at w has weights 2,1,1,1 from neighbours of a perpendicular
pair of mates of X. Each member of this pair accounts for at
least two occurrences in full contexts. One member is ordinary
since H = 3. Its two occurrences are necessarily contacts
through extras, as w is the sole active ordinary ray and has
no mate among the inactive slots. This gives l ≥ 2 for that h,
and each other ordinary h gives l ≥ 1. Again U ≥ 8. This
completes the table.

## 3. Applying the repair inequalities to retained contacts

The table of [056aa](056aa-repairing-active-pairs.md) with the
directed version of [056ac](056ac-directed-contacts.md) applies
to the retained constraints. Here is why the weakening is safe.

* The winner argument in [044](../winner-contact/044-simultaneous-winners.md)
  can reject a winner only for a retained adjacency. Its proof
  that an unhit basis yields a clash between disjoint bases uses
  only that the retained adjacencies are genuine perpendicularities.
  All adjacencies within a base are still imposed. Thus covering
  the contexts with active choices and avoiding retained contacts
  would suffice.
* The omission and restoration in 056ac §1 use all perpendicular
  pairs for the eight-base existence theorem and need only retained
  conflicts in the restoration. Thus each directed degree is
  positive.
* The arc enlargements of 056ac §2 need to price only clashes
  along retained contacts. The test for which endpoint's enlargement
  must be priced uses the true geometry of that contact and its
  incident bases. No additional pair enters the sum.

Consequently two pair contexts with endpoints of directed degree
one would require at least 30, 29 or 27 retained contacts for
b = 2, 3 or 4 respectively. Each contradicts the table above.
