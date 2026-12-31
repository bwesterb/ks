# Two repairs require two horizontal slots without active blockers

Take exactly nine geometric bases on a union R of distinct
real rays in dimension three. Prescribe a ray v at one,
possibly external. Require one selection in each basis and
at most one on every perpendicular pair, including the
pairs at v.

Call a ray horizontal if perpendicular to v and active
otherwise. A **slot** is one occurrence in a basis F.
Say a slot, even a horizontal one, has an active blocker
if some active perpendicular ray occurs in a basis
disjoint from F.

**Theorem, computer-assisted.** Suppose selection fails
and two repairs are available in the sense of
[056ae](056ae-blockers-on-both-sides.md). Then **at least
two horizontal slots have no active blocker**. Equivalently,
if all but at most one horizontal slot have active blockers,
at most one repair is available. The conclusion
counts occurrences and allows both slots to use the
same horizontal ray.

Here a repair is counted per binary pair per side on which
at least one endpoint lacks blockers, orienting active rays
towards v. Two repairs may be on opposite sides at one
pair. One may discard perpendicularities between active
rays outside the bases if failure persists. All contacts
to horizontal rays in the conclusion are measured in
the full geometry.

This goes beyond the forced-one application of
[056bp17](056bp17-every-mate.md). It concerns a single
forbidden pole on nine bases and needs no tenth basis.
For example, if every horizontal ray except possibly one
private ray has an extra neighbour which is active, then
the one-repair bound holds. An extra means a
perpendicularity outside all nine bases. Every occurrence
of such a ray has its extra neighbour as a blocker.

## 1. A contact count

Assume a counterexample. Every active slot has an active
blocker by [056ac](056ac-directed-contacts.md). Call the
at most one horizontal slot lacking an active blocker the
exception, if present.

By [027c](../zero-arcs/027c-nine-required.md) v is external.
By [056bz](056bz-nine-on-twenty-two.md) there are at least
23 rays. By [056am](056am-two-full-triples.md) and
[056bp10](056bp10-no-threefold-horizontal.md) there are
at most six horizontal slots and no horizontal ray occurs
more than twice. Let k be the number of horizontal slots,
p the number of repeated horizontal rays and H = k−p
the number of distinct horizontal rays.

Let E be the number of distinct contacts, meaning
perpendicular pairs witnessed across disjoint bases,
in the full geometry. Let m count the retained active
contacts. Every horizontal ray except possibly one has
a contact to an active ray, and these charges are distinct.
If there is no exception or it occurs at a repeated ray,
all H charges apply. Use the costs L for m in
[056bp15 §1](056bp15-twenty-seven.md). Then

    E ≥ m + H − 1 ≥ L + H − 1 ≥ 29.

| k | L+H at p = 0 | p = 1 | p = 2 | p = 3 |
|---|---:|---:|---:|---:|
| 1 | 33 | | | |
| 2 | 32 | 31 | | |
| 3 | 32 | 31 | | |
| 4 | 31 | 30 | 35 | |
| 5 | 31 | 30 | 32 | |
| 6 | 33 | 32 | 31 | 35 |

At E = 29 one has p = 1 and k = 4 or 5. The exception
is a private horizontal ray u without **any** contact.
Each other horizontal ray has exactly one contact,
to an active ray. In particular no two horizontal rays
are perpendicular. We have m = L, so every active
contact outside the bases is necessary for failure.
Indeed deleting one preserves the two available repairs.

## 2. Intersections and duplicates

Put r = 27−|R| ≤ 4. Let I count pairs of intersecting
bases, J pairs of disjoint bases missing a contact and
D duplicate witnesses beyond the first per contact.
A disjoint pair witnesses at most one contact, so

    I + J + D = 36 − E ≤ 7.

### No basis contains three repeats

Suppose F consists of three repeated rays. It intersects
s other bases, with s the sum of the three multiplicities
minus three. Each extra at an axis of F of multiplicity
a meeting a ray of multiplicity b has ab witnesses.
Indeed all respective bases are disjoint, or their common
ray would complete a basis on the extra. Its ab−1
duplicates pay for all b witnesses involving F, since
a ≥ 2.

Any other contact across F requires a fourth repeated ray.
In that case all four have multiplicity two, and this
fourth ray can be a mate of at most one axis of F by
uniqueness of the common perpendicular. Thus it can give
at most one further witness involving F. In the first
case I ≥ s and D+J ≥ 8−s. With a fourth repeat we have
s = 3, I ≥ 4 and D+J ≥ 8−s−1. Both contradict the count.

Consequently any disjoint subfamily has no transverse
orthogonal triple. Such a triple would be a geometric
basis containing three repeats. We use the dense-frame
tests recalled in
[056bp16 §1](056bp16-private-forced-one.md). Seven disjoint
bases have at least one miss, and eight have at least
three. In either equality case every further basis hits
at most five of those old bases, counting contacts only
to disjoint ones.

### The graph of repeats

Join two repeated rays if they share a basis. This graph
is a forest. A cycle uses at most four rays. A triangle
would give a basis of repeats and a square violates
uniqueness of the common perpendicular. Write aₓ for the
multiplicity of a repeated ray x, and put

    D₀ = Σ [(aₓ−1)(aᵧ−1)−1] + Σ (aₓ−1),

summing first over edges xy, then over vertices x of
degree at most one. For each xy the other occurrences
of x and y give the indicated duplicates on their mate
edge. Any two corresponding bases are disjoint since
otherwise the common ray creates a cycle or identifies
two bases.

Each isolated repeat needs an extra. Without one it
cannot have a blocker at any occurrence, since all its
mates occur only in their basis with it. For a leaf the
same reasoning applies at its one basis containing another
repeat. A mate from this basis can never witness a
contact across a disjoint basis there. Thus all these
vertices need extras, with at most one possible saving,
a twofold horizontal leaf whose indicated slot is the
exception. For each required extra charge aₓ−1 duplicates.
An extra joining two repeated rays pays for both charges
by the product count above.

We obtain D ≥ D₀ unless that leaf has no extra, in which
case D ≥ D₀−1 but E ≥ 30 since the exceptional ray has
another occurrence. Thus always

    I + J + D₀ ≤ 7.                                             (1)

### Higher multiplicities

A fourfold or fivefold ray is excluded by (1), as are
two threefolds. For example a fourfold has at most one
other repeat available, so gives at least six intersections
and three duplicates in D₀. A threefold with two twofolds
gives I = 5 and D₀ ≥ 3. If both twofolds meet it their
mate contacts alone cost two duplicates, besides the two
leaf charges. A threefold with a twofold meeting it gives
I = 4 and D₀ = 4.

A lone threefold is active. It gives I = 3, D ≥ 2 and
p = 0, so E ≥ 30 implies J ≤ 1. Delete two of its
bases. The other seven must miss a contact, and putting
one basis back would hit all six disjoint ones, impossible.

A threefold with a disjoint twofold would have I = 4,
D₀ = 3, J = 0. Between the groups of three and two bases
all six pairs would have contacts. Their centres cannot
be perpendicular since that gives five duplicates.
A mate on either side can meet at most one opposite
mate, by the common perpendicular rule. Without a centre
hitting an opposite mate there are at most four contacts.
At most one such hit is possible since the mate must be
the common perpendicular of the centres. A hit from the
threefold leaves one opposite basis needing contacts to
three bases through just two mates. A hit from the
twofold leaves four contacts on a two-by-two rectangle
between mates, impossible by
[026b](../flat-winners/026b-no-38.md).

## 3. Twofold repeats

The repeat graph is now a union of paths and isolated
vertices, I = r, and D₀ counts the leaves and isolated
vertices. We first take r ≥ 2.

* An edge on two repeats as the whole graph would give
  J ≤ 3. Deleting their common basis leaves eight disjoint
  bases. At three misses the deleted basis would hit all
  six disjoint old bases. An edge and an isolated repeat
  give J ≤ 1. Delete the common basis and one occurrence
  of the isolated repeat. The remaining seven must miss
  a contact, so the latter deleted basis hits six of them.
* A path on three repeats gives four bases in succession
  plus five singletons. Deleting the two internal bases
  leaves seven disjoint bases. At J ≤ 1 putting one
  internal basis back gives six contacts. Hence J ≥ 2.
  A path on four repeats gives five successive bases and
  four singletons. Deleting the second and fourth bases
  leaves seven disjoint bases, so J ≥ 1. In either case
  (1) is tight. With D ≥ D₀, E = 29 would require a
  repeated horizontal ray with just one contact. Each
  leaf has both a mate contact and an extra, and each
  internal vertex has two mate contacts.
* The only other nonempty repeat graph with an edge
  permitted by (1) is a path on three vertices plus one
  isolated repeat. Here J = 0 and D₀ = 3. Again (1) is
  tight, and with D ≥ D₀ only the isolated vertex can
  be the repeated horizontal ray.
* In these tight path cases the saved leaf of §2 is
  impossible. Otherwise E ≥ 30 forces D = D₀−1, so the
  internal vertex next to that leaf has no extra. It is
  active since it belongs to a basis with the horizontal
  leaf. At its occurrence away from the leaf, its only
  possible blocker across disjoint bases would be the
  leaf itself, which is inactive.

It remains to consider graphs with all repeats isolated.
Four are excluded by (1). With three repeats, J ≤ 1.
At J = 0, D = 3 the directed three-cycle exclusion of
056bp15 §2 applies. It uses no private degree bound.
With two repeats, J ≤ 3 and J ≥ 2 as in 056bp16 §2.
At J = 2 the misses are both among singletons and D = 2
is impossible by the same check. Indeed both counts in
its Covers column equal the All slots column, so the
private-slot requirement can be omitted. Thus in all
remaining cases E = 29.

## 4. Zero or one repeat

With no repeat the bases are disjoint, giving E ≤ 30
by [057i](../frame-cliques/057i-nine-disjoint-bases.md).
As p = 0, equality is necessary. There is one private
horizontal u without any contact. The other three or
four horizontal rays have one contact each, with no
two horizontal rays perpendicular. This is exactly the
disjoint check of 056bp17 §1.

With a single repeat x we have D ≥ 1. Deleting either
of its two bases X₀,X₁ leaves eight disjoint bases. If
J ≤ 3, equality at three misses would leave the deleted
basis hitting seven. Hence J ≥ 4 and E ≤ 30.

At E = 29 we have p = 1 and x has just one contact.
Thus D = 1, J = 5. The private horizontal u with no
contact is in a singleton W. The sole extra of x has
target z in a singleton Z different from W, since
otherwise z and v are two common perpendiculars of
x and u. All hypotheses needed for the five-miss
enumeration of 056bp17 §§2–5 hold. To see the miss bound
there, every eight disjoint bases include W with its
unused slot, impossible in the unique three-miss
pattern of 057i. All slots except u have contacts,
and all active slots have active blockers.

At E = 30 necessarily J = 4, D = 1. The misses are
all among the seven singletons, since at three misses
on deleting an X the deleted basis would hit six old
bases. Again each singleton has at most two misses,
as in 056bp16 §3. Use the indices of
[056bp17 §3](056bp17-every-mate.md). Write Z for the
singleton hit by x. Each of the six others has contacts
to both X bases. These six cannot all use the same
slot in one X, since their graph would be triangle-free
by the index rule. There are at most four
misses. Each of the twenty triples would need a miss
and each miss belongs to just four triples. In particular all X slots have
contacts.

* At p = 0 again there must be a private horizontal u
  with no contact and three or four further horizontal
  rays of contact degree one, pairwise nonperpendicular.
  Thus u lies in a singleton W. If W differs from Z
  this is the unanchored-x case of 056bp17 §4. If W is
  Z use case 0 below.
* At p = 1 the one contact xz must be to an active
  slot or both occurrences of x would be exceptions.
  Every other horizontal ray lies in one of the six
  complete singletons outside Z. They all have the
  same indices and there are at most two such other
  horizontal rays by the reflection proof in 056bp16 §3.
  Here the proof needs only the uniqueness of the
  indices and the two reflected possibilities. The
  horizontal rays need not be pairwise nonperpendicular.
* If every horizontal slot has an active blocker,
  E = 30 forces k = 4 or 5 with no horizontal-horizontal
  contact. This is the order-29 case of 056bp16 §3.
  If there is a private exception u without any contact,
  its singleton W differs from Z and the anchored-x
  four-miss check of 056bp17 applies.
* The last possibility is an exception u meeting
  another horizontal ray c. Thus there are four
  horizontal slots, x twice and u,c once each.
  The three losses are xz, uc and the required
  active blocker at c. Therefore c has just one
  contact besides uc and m = 27 = L. This is case 1
  below.

## 5. Finite checks

In all the cases below failure needs every active
contact outside the geometric bases, since m = L.
Use the witness test of 056bp17 §4 on the full graph.
Each such contact must admit an assignment violating
only that contact. This works also for an active repeat.
Forcing its selection satisfies all bases containing it.

[horizontal_slots.py](horizontal_slots.py) enumerates miss
sets up to the indicated symmetries.
[horizontal_slots.cpp](horizontal_slots.cpp) uses the labels
and counts below. The nine bases are numbered 0 through
8. In every case 0 and 1 share x, and the slot u is
distinguished in its basis W.

* **Cases 0 and 1.** Base 2 is Z. In case 0 put u in Z
  outside the contact xz. Permute the other six singletons.
  In case 1 put u and c in bases 3 and 4 and fix the
  contact uc, then permute 5 through 8. Give the six
  complete singletons their two indices as in 056bp17.
  Fix the first at 00 and allow swapping X bases.
  In case 1 fix the second at 00 too. Impose the
  triangle rule separately for each index. Fill the
  remaining contacts and in case 0 try all possible
  additional horizontal sets from the slots of contact
  degree one, forbidding adjacency and common neighbours.
* **Cases 2 and 3.** These have two and three isolated
  repeats respectively, x first, then each further
  repeat in two successive bases. The sole repeated
  horizontal is x. Allow permutations of further groups,
  swaps within groups and permutations of singletons.
  Mark W among bases outside the x group.
* **Case 4.** There are four repeats, x isolated and
  three forming a path. Bases 2 through 5 in succession
  share the three repeats. Permit path reversal, swapping
  the two X bases and permuting the final three singletons.
  Again W is outside the X bases.
* In cases 2 through 4 use the seven- and eight-base
  tests of §2 on every disjoint subfamily of those
  sizes. Fill the contacts with D = 7−r−J, including
  the two fixed mate contacts in case 4. Each extra
  consumes all pairs of bases containing its endpoints.
  Reserve one duplicate for each repeat still requiring
  an extra and forbid a second at x. Try one or two
  further private horizontal slots of contact degree
  one, requiring no adjacency or common neighbours
  between any two horizontal rays.

At each search node fill a remaining pair of bases with
fewest contact options. Forbid new triangles and squares,
and use fresh private slots in order. Never use u beyond
the prescribed contacts. In case 1 the triangle u,c,v
is allowed since v is external. The slot test checks
participation of private slots other than u. All
remaining restrictions can be imposed after filling.

| Case | J | Forms | Roots | Nodes | Covers | Slot test | Horizontal sets | Fail selection | Left |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 4 | 19 | 341 | 45,620,134 | 6,688,366 | 6,661,678 | 346,438 | 234,325 | 0 |
| 1 | 4 | 191 | 424 | 22,381,547 | 12,074,930 | 11,966,513 | 11,561,729 | 5,906,749 | 0 |
| 2 | 2 | 7 | 7 | 1,246,353 | 3,992 | 3,992 | 584 | 544 | 0 |
| 2 | 3 | 214 | 214 | 70,480,268 | 93,410 | 93,398 | 7,708 | 5,677 | 0 |
| 3 | 0 | 2 | 2 | 39,006 | 0 | 0 | 0 | 0 | 0 |
| 3 | 1 | 18 | 18 | 46,427 | 0 | 0 | 0 | 0 | 0 |
| 4 | 0 | 3 | 3 | 98 | 0 | 0 | 0 | 0 | 0 |

Run here with assertions enabled. The C++ check takes
about 26 CPU seconds.

    set -o pipefail
    g++ -std=c++17 -O3 -march=native horizontal_slots.cpp -o /tmp/hslots
    python3 -B horizontal_slots.py | /tmp/hslots

This excludes the counterexample.
