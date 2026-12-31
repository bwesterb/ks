# A small active contradiction leaves fifteen rays off any external plane

**Theorem, computer-assisted.** Let a finite uncolourable family
of distinct real rays in dimension three omit a direction X. At
any distinct direction Y, call the rays distinct from Y and
nonorthogonal to Y active. The active contexts are all triples
of active rays and all perpendicular active pairs spanning Y.

Suppose **some set of at most seventeen active rays** admits
no independent selection hitting all its active contexts.
Then **at least fifteen active rays lie outside X⊥**. There
is no order bound, and Y may be absent.

For example, if a ray Y leaves exactly nineteen active rays and
there is such a small contradiction, every plane with normal
outside the family contains at most four of those nineteen.
Equivalently, if some plane with absent normal contains all
but fourteen active rays, a contradiction at Y needs at least
eighteen active rays. The latter statement uses X distinct from Y.

## 1. Old active rays

If X and Y are perpendicular, use them in an orthogonal frame.
By [047f](../interior/047f-fourteen-interiors.md), at most
fourteen interiors would force a subset containing X. Assume
henceforth that X and Y are nonorthogonal. Adjoin Y if needed,
leaving X absent, and impose all geometric bases and pairs.
Use X only as an auxiliary direction in geometric tests.

Let F be the set of active rays outside X⊥. Call the other
active rays leaves. Each member of F is perpendicular to at
most one leaf, by uniqueness of its common perpendicular with
X. No active triple uses two leaves, since their completion
would be X. Two leaves cannot span Y.

Suppose |F| ≤ 14. Take a smallest contradictory set of active
rays and call them old. By [028](../active-rays/028-fifteen-active-rays.md)
their number n is fifteen, sixteen or seventeen. Delete any
active vertices outside the old set that are in no basis. This
preserves uncolourability since each such vertex could be
restored at zero. In particular every remaining new leaf
occurs in an active context, with at least one member of F.

Use the old graphs of [057zr §1](057zr-active-restrictions-at-ten.md).
They may omit some perpendicularities and required pairs,
but represent every active triple on the old vertices.
In a graph mark n−m old leaves. If there are m old members of
F this represents all old leaves. For a lower bound on m
we can mark just some leaves. Two marked leaves have no
common active neighbour. Adjoin X perpendicular to all marked
leaves for the [squared-cosine test](../squared_intervals.hpp)
at depth one.

## 2. Fifteen old rays

Marking four old leaves gives two trials and no survivor,
so there are at least twelve old members of F. Use the
closure of [030b](../active-extension/030b-extending-the-fifteen.md).
It contains the old vertices. Each new leaf outside the
closure must have a neighbour in F **outside the closure**.
Indeed a triple with its two companions inside would already
give the leaf by completion. If its context is a pair spanning
Y, the leaf is given by projecting Y onto the perpendicular
plane of its partner.

The neighbours thus obtained are distinct. At most two
members of F are outside the closure since |F| ≤ 14.
There are therefore at most four active rays outside the
closure, contrary to the five required in 030b.

## 3. Sixteen or seventeen old rays

The initial tests give the following counts. The numbers of
old graphs are one at n = 16 and 57 at n = 17.

| n | m | Markings | After intervals |
|---:|---:|---:|---:|
| 16 | 12 | 7 | 0 |
| 16 | 13 | 39 | 1 |
| 16 | 14 | 52 | 52 |
| 17 | 12 | 203 | 0 |
| 17 | 13 | 1707 | 49 |
| 17 | 14 | 4458 | 1329 |

Thus there are thirteen or fourteen old members of F, and
at most one new member z of F. By
[030d](../active-extension/030d-eighteen-active-reduction.md)
there must be **at least nineteen active rays**, since a
contradiction is already present on at most seventeen.

A new leaf can occur with old vertices alone in two ways.
It can pair with one old member of F to span Y, or form
a triple with two old members of F. Call either possibility
an event. Test each event as in
[057zt §2](057zt-active-restrictions-at-eleven.md). The old
members of F used cannot already have a marked leaf neighbour.
A new partner in a pair cannot replace a known pair partner.
For a triple its two old members cannot have a common active
neighbour or already be a pair spanning Y.

The following table counts surviving markings by number of
events passing the individual test.

| n | m | 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 13 | 1 | 0 | 0 | 0 | 0 |
| 16 | 14 | 36 | 12 | 4 | 0 | 0 |
| 17 | 13 | 44 | 5 | 0 | 0 | 0 |
| 17 | 14 | 988 | 244 | 73 | 20 | 4 |

For each new leaf that has such an event, choose one.
The chosen events use disjoint old members of F. At most
one other new leaf is possible, since any other must have
a context with z. Call that leaf l when present. Its context
with z can only be

* a triple with an old member of F, called B, or
* a pair spanning Y, called D.

This accounts for all active rays. In particular n = 16
is impossible. Even counting z and l when m = 13 there
would be at most eighteen active rays.

For n = 17 enumerate the chosen events on distinct new leaves,
requiring at least nineteen active rays. When z is used,
allow it without l, with B, or with D. Represent each new
pair spanning Y by the edges of the pair and its two edges
to a formal completion perpendicular to Y. Add the edges
from X to every new leaf. After the depth-one interval test
the cases are as follows.

| m | Chosen events | Other new vertices | Graphs |
|---:|---:|:---|---:|
| 14 | at least 2 | none | 74 |
| 13 | 1 | z alone | 5 |
| 13 | 0 | z,l in B | 261 |
| 13 | 1 | z,l in B | 21 |
| 13 | 0 | z,l in D | 49 |
| 13 | 1 | z,l in D | 5 |

## 4. Colouring with Y zero

Use the uniform choices of
[030c](../active-extension/030c-eighteen-nonorthogonal.md).
For clarity, given a choice of active ones meeting the active
triples, a horizontal ray perpendicular to an active one
is forced zero. Every pair spanning Y that has no active one
forces its horizontal completion to one. The other horizontal
choices can be made freely, picking one in each perpendicular
pair, unless there is a conflict. The four tests in 030c
exclude perpendicular active ones, a pair of forced horizontal
zeros, an active one perpendicular to a forced horizontal one,
and a pair of forced horizontal ones. For each test allow
every possible pair spanning Y on the represented rays,
including missing edges.

For the rows other than D, check further possible active
triples. A further triple must have a new vertex. It cannot
use two leaves, contain a known pair spanning Y, require
an edge closing a square, or give an existing edge a second
completion. For each candidate insert all its edges and
apply the interval test. Require a single choice also hitting
all surviving candidates. Every row admits a uniform choice
at depth one.

For D, l occurs only in that pair. Indeed l has no event with
old vertices by the priority given to such events in §3.
It cannot occur with another leaf, and its pair with z has
a horizontal completion. Any further triple through z uses
two old members of F, since its only leaf neighbour is l.
Test these triples individually. There are eleven surviving
ways to specify one. With that triple represented, check
all further possibilities and seek a uniform choice just
as above. This succeeds in all eleven.

## 5. When only the new pair remains

We are left with D and no further context using z or l. Remove
z,l and their formal horizontal completion H from the test.
Every active triple on the other vertices is represented.
Indeed m = 13 allowed at most one event. The old triples
were already present, and every triple involving the other
new leaf would be that event.

Choose a uniform colouring on the remaining graph with Y zero.
Write S for the selected active rays. To restore the pair, try
each one of H,z,l selected. The following three obstructions
are necessary for **all three extensions** to fail.

* H is perpendicular to a member of S or to a horizontal one
  forced by a pair spanning Y missed by S.
* z is perpendicular to a member i of S.
* l is perpendicular to a member j of S.

For the first test use the horizontal freedom in §4. If H
can be one, keep both new active vertices zero. Otherwise H
can be zero. Selecting either z or l then adds no horizontal
restriction since H is its only possible horizontal neighbour.
This proves the three necessary conditions.

The three blockers must be distinct, since a ray perpendicular
to two members of a basis is its third member. Also i cannot
be a leaf, j cannot already have a leaf neighbour, and i,j
are nonorthogonal. Impose the three facts together, using
a formal horizontal completion for an unrecorded pair if
needed. The 1,953 joint tests all fail at depth one or eight.
Thus the pair can be restored. All possibilities have been
excluded, proving the theorem.

## 6. Reproduction

Run [plane_active.py](plane_active.py) with assertions enabled,
a C++20 compiler and the complete order-seventeen log or
logs as in 030c. It uses [eleven_active.py](eleven_active.py)
for the event tests and the helpers of 030c and 030d for
the old graphs and horizontal choices.

```sh
python3 -B plane_active.py /tmp/ks-ctx17
```
