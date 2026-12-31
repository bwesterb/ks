# Contacts when an ordinary ray is forced to one

Let u occur twice and be forced to one in a system of real
rays in dimension three with ten geometric bases. Require
all perpendicular pairs. Write n for the number of rays in
the union of the ten bases. Call the two bases containing u
wings and the other eight bases rows. The four wing slots
other than u are its mates.

Count contacts between **slots** in disjoint original bases.
Write A for the number from a mate to a row, called anchors,
and E for the number between rows. Ignore contacts to u.

**Theorem.** Under these assumptions

    7 ≤ A ≤ 16,       E ≤ min(n−1, 26),       A + 2E ≥ 41.

In particular E ≥ 13, rising to 17 at A = 7. The hand
argument gives A + 2E ≥ 40. A short finite check excludes
equality without numerical geometry.

The bounds apply even after retaining any subset of the
contacts still preventing selection in the following formal
problem. At u zero choose one mate per wing and one slot per
row, with no retained contact selected at both ends. Repeated
rays have separate slots.

## 1. Starting bounds

By [056bq](056bq-ten-forcing-one.md) we have n ≥ 25.
Every mate occurs just once by
[027c](../zero-arcs/027c-nine-required.md), since it cannot
be selected. Thus the 24 row slots represent n−5 distinct
rays with repetition excess 29−n ≤ 4. No odd incidence
cycle on the eligible slots is possible. Such a cycle would
need at least five distinct repeated rays, since three bases
cannot form a cycle on three joining rays. By
[056al §1](056al-splitting-repeated-slots.md) the formal
problem with all contacts is impossible.

At least 29−n pairs of rows intersect, giving E ≤ n−1. For
n ≥ 28, at most one repetition is available, so no geometric
triple can be assembled across three disjoint rows. Each
seven rows have at most twenty contacts, trivially if two
intersect and by [057f](../frame-cliques/057f-almost-all-contacts.md)
otherwise. Thus 6E ≤ 8·20, giving E ≤ 26.

In one row at most one slot can be anchored at each wing
by uniqueness of a contact between disjoint bases. A slot
cannot have two anchors, since it and u would be two common
perpendiculars of the mates. This gives A ≤ 16.

For each mate v the number d(v) of anchors at v satisfies

    1 ≤ d(v) ≤ 5.

Indeed with no anchor one could omit that wing, give u
zero by [057c](../type-costs/057c-one-and-two-terminal-table.md)
and restore v. For the upper bound omit the wing and try
selecting v on the other nine bases. Failure is necessary.
At most six bases meet the plane perpendicular to v by
[056am](056am-two-full-triples.md), including the other wing.

The two wings cannot each have a mate with just one anchor.
Select those two mates. On the eight rows use 027c with a
common perpendicular of the two blocked slots to avoid both.

## 2. A threshold of 34

Every slot in a row needs a retained contact to another row.
Otherwise choose the opposite mate in its anchoring wing,
using either mate of any wing in the absence of an anchor.
Prescribe this mate one with its wing and the row omitted.
027c meets the other eight bases, giving u zero. Restore the
mate and the slot in the formal problem.

**Claim.** When A + E ≤ 33, choosing any mate as pole and
omitting its wing leaves at most one available repair in
the sense of [056ae](056ae-blockers-on-both-sides.md).
Moreover each wing uses at least three of its four directed
positions as in [056bp3](056bp3-three-wing-budgets.md).
These are the two directions along each of the two mate
lines, used by projecting anchored slots oriented towards u.

For the proof let v be the chosen mate and w its opposite.
As in 056bp3 §2 remove u from the other wing and exactly
the d(v) slots anchored at v. There are 1+d(v) binary
pairs in the residual nine bases. The number m of retained
contacts left satisfies

    m ≤ A + E − 2d(v) − d(w).

Indeed besides the lost anchors there is at least one row
contact per removed slot. None joins two such slots since
that would give another geometric basis at v.

The two-repair inequality gives the following table, using
[056by §2](056by-six-pairs-in-two-planes.md) at six pairs.

| d(v) | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Minimum m | 30 | 29 | 27 | 25 | 27 |
| Minimum m + 2d(v) | 32 | 33 | 33 | 33 | 37 |

The formal slot and zero-height conventions of 056bp3 apply.
In particular at a binary pair any blocker across disjoint
bases has positive height at v, since otherwise it is the
removed label, the unique common perpendicular of its
endpoint and v.

Consequently two repairs at A + E ≤ 33 require
d(v) = d(w) = 1. The pole wing then uses just two directed
positions, one at each mate. Take the other wing for a
new pole. One of its two choices puts these two directions
on opposite sides in the repair test. Indeed the signs of
the dot products of the pole with these perpendicular
directions have opposite product for the two choices.
This gives two repairs in the former pole wing as in
[056bp §2](056bp-four-wings.md), forcing both mates in the
new pole wing also to have just one anchor. This contradicts
§1. The same change of pole excludes any wing using only two
directions, proving the claim.

In particular A ≤ 6 would give A + E ≤ 32 and hence at
least three directions in each wing. Equality would give
just one anchor at a mate in each wing, again impossible.
Therefore A ≥ 7.

## 3. Slots of degree one

Let D be the number of retained contacts at a row slot.
Call a slot low if D = 1. By §2 its contact goes to another
row, and we draw an arrow to the other slot of this contact.
This arrow is on formal slots.

* A target cannot itself be anchored. Otherwise prescribe
  its anchoring mate at one with that wing and the source
  row omitted. Use 027c and restore the source.
* Two arrows have different targets. Indeed their sources
  would be in different rows by uniqueness of a contact.
  Omit those two rows and prescribe u and the target zero
  on the other eight by selecting a common perpendicular.
  Restore the two sources. Their only contacts go to the
  target, so they do not conflict.
* A row receiving an arrow cannot contain any low slot
  except the target itself. Suppose a low slot in R points
  into S and some other slot in S points to t. The second
  contact cannot go back to R since the two rows already
  have a contact. Omit R,S and prescribe u and t zero on
  the other eight. Restore the two low slots, missing the
  first target by choosing the other slot of S. This also
  works entirely on formal slots.

Thus each mutual pair occupies two rows with just one low
slot apiece. All other arrows run from rows containing low
slots to rows with none.

Let L count the low slots, M the mutual pairs, P the other
rows with low slots, and Q = 8−2M−P the rows without. The
following inequalities hold.

    P ≤ L − 2M ≤ min(3P, 3Q, PQ),
    2L − 2M + A ≤ 24.

The first line counts arrows between P and Q. The second
counts low slots and targets, all unanchored, counting the
mutual ends just once.

When A + E ≤ 33 we have the additional bound

    A + L + 4M + 3P ≤ 28.

Indeed at most one row anchored at a given mate can contain
a low slot. Two such rows would give two different pairs
with a repair on choosing that mate, contradicting §2.
Thus all rows with low slots together carry at most four
anchors. The Q rows have at most 3Q−(L−2M) remaining slots
for anchors.

## 4. Counting low slots

Let S = A + 2E be the sum of D over the 24 slots. Suppose
S ≤ 40. Then A + E = (S+A)/2 ≤ 28, so all of §3 applies.
Also S ≥ 48−L, as the slots other than low have degree at
least two. Thus L ≥ 8.

* For M = 4 the last bound of §3 gives A ≤ 4.
* For M = 3 we have PQ ≤ 1 and hence L ≤ 7.
* For M = 2 we have PQ ≤ 4, so L = 8 and P = Q = 2.
  The last bound of §3 gives A ≤ 6.
* For M = 1 we have P ≥ 2. At P = 2 there are at most
  six nonmutual arrows. At P ≥ 3 the last bound of §3
  gives L ≤ 8.
* For M = 0 we have 2L ≤ 24−A ≤ 17.

Thus L = 8, S = 40 and all sixteen other slots have D = 2.
In particular A is even. Substitution in §3 gives just

    (A,M,P) = (8,0,3), (8,0,4), (8,1,2), (10,1,2).

## 5. Excluding equality

The [checker](two_wing_slots.cpp) uses the following
finite argument. Construct the simple bipartite graph of the
eight minus 2M nonmutual arrows by listing sorted P-tuples
of nonempty subsets of Q. Require degrees at most three
and keep the least sorted tuple under column permutations.
Add the M mutual pairs. At each row, each wing gives no
anchor or one at either mate. A target, a low slot and an
anchored slot are three different roles, except that mutual
arrows use low slots as targets. Thus the anchor set at
each row and the arrow graph specify these roles up to
permutations of slots.

Enforce the bounds on the four d values and at most one
row with a low slot per mate as in §§1 and 3. Sort anchor
masks among rows having identical outgoing sets, among
columns having identical incoming sets and within a mutual
pair. The only possible additional contacts run between two
of the sixteen slots other than low. An anchored slot or
a target needs one more contact, any other needs two.

List trials for the formal problem as follows.

1. Choose one slot in each of the Q rows.
2. In each mutual pair choose a low slot in one row and a
   slot other than low in the other, in both possible orders.
3. In each of the P rows choose a low slot if any of its
   targets was missed. Otherwise choose a slot other than low.
4. Skip a trial if it blocks both mates of any wing.

Each such trial extends to the wings and avoids the arrows.
Thus it requires some additional contact between its selected
slots. List all possible such contacts, excluding same-row
choices and row pairs already used by arrows. Branch on
one unmet trial or one unfilled slot degree with fewest
available options, removing earlier siblings and the other
options using the same two rows. Remove all options at a
slot when its degree fills. A trial or degree with too few
options ends that branch.

Run from this directory with assertions enabled.

    g++ -std=c++17 -O3 -march=native two_wing_slots.cpp -o /tmp/wings2
    /tmp/wings2

| A | M | P | Arrow graphs | Anchor assignments | Search nodes | Surviving |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0 | 3 | 11 | 4,876 | 1,644,576 | 0 |
| 8 | 0 | 4 | 29 | 13,368 | 495,896 | 0 |
| 8 | 1 | 2 | 2 | 3,520 | 1,003,450 | 0 |
| 10 | 1 | 2 | 2 | 296 | 78,800 | 0 |

This excludes S = 40 and proves the theorem.
