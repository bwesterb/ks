# One repair per mate on twenty-seven rays

Let ten geometric bases on a union of 27 real rays in
dimension three force a ray u to one. Impose one selection
per basis and at most one on each perpendicular pair.
Prescribe a mate v of u at one and omit their basis.

**Theorem, computer-assisted.** On the nine remaining
bases **at most one repair is available**. Thus, except
possibly at one binary pair, each endpoint of every pair
has active blockers on both sides of the plane of the
pair. Even at that exception there is a side supporting
both endpoints.

Use the definitions of
[056ae](056ae-blockers-on-both-sides.md). One repair is
counted per side of a pair on which some endpoint lacks
a blocker. The theorem extends
[056bp12](056bp12-one-repair-per-mate.md) and
[056bp13 §4](056bp13-two-repairs-at-five-pairs.md).
As there, one may discard row edges outside all bases
provided u is still forced and all anchors are kept.

## 1. Costs and losses

The q bases of u are the wings, the other 10−q bases
the rows. By [056bp5](056bp5-two-wings-at-most.md),
q is one or two. Every mate is private by
[027c](../zero-arcs/027c-nine-required.md). The rows
therefore have 4−q excess occurrences. Write d for the
number of row slots anchored at v, meaning perpendicular
to v. On the nine remaining bases, removing rays
perpendicular to v leaves k = d+q−1 binary pairs.
As in 056bp13 §4,

* 1 ≤ k ≤ 6 and d ≥ 1,
* each anchor occurs at most twice,
* when q = 2 every mate has between one and five
  anchored slots.

These facts also follow directly from 056bp13's inputs
[056am](056am-two-full-triples.md),
[056bp10](056bp10-no-threefold-horizontal.md) and
[056bp6](056bp6-two-wing-budgets.md). The change in
order does not affect the argument.

Suppose two repairs are available, possibly at one pair.
Count m distinct active contacts on the nine bases,
requiring occurrences in disjoint bases. We use 056bp13 §4
and [056by10](056by10-stronger-shared-gaps.md).

| k | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Minimum L for m | 32 | 30 | 29 | 27 | 26 | 27 |
| With labels 2+2, 2+2+1, 2+2+2 respectively | | | | 33 | 29 | 32 |

It suffices in all upper bounds and searches to count
the full geometric contacts. This can only increase m.
In particular the searches below use every contact
between rows, even in the version with discards.

Let J count disjoint pairs of rows with no contact.
For each disjoint pair having a contact, call the pair a
witness of that contact. It witnesses at most one.
Write p for the number of repeated anchors at v. The
argument of 056bp12 §1 applies to the incidence forest
of rows and repeated rays. In particular every slot
needs a row contact witnessed across a disjoint row.
Indeed, in the formal problem one could otherwise
restore the slot after omitting its row and one wing
and prescribing a compatible mate there, using 027c
on the other eight bases.

Removing the d anchors costs at least d witnesses.
Beyond these we lose at least s more through removal or
duplication, where one may take

* s = 2 if a row contains at least two repeated rays,
  by the two leaves of 056bp12 §1,
* s = 4−q−p otherwise, by the isolated repeated rays
  there.

When q = 2 let c count the distinct row rays anchored
at the two mates r,s' in the **other** wing. Set c = 0
when q = 1. An anchor at v cannot be one at another
mate, by uniqueness of the common perpendicular. If I
is the number of intersecting row pairs, this gives

    m ≤ binomial(10−q,2) − I − d − s + c − J.

When q = 2, c−J ≤ 6 by 056bp12 §2. For each of r,s'
choose one representative row per distinct anchor. For
h representatives there are at least h−3 misses within
that group, by the absence of a four-clique of pairs.
In either case I ≥ 4−q, with equality only if every
repetition is twofold. Hence

    L ≤ m ≤ 33 − k − s.

## 2. One wing

There are nine rows. If s < 2 all repeats are isolated
and p ≥ 2. For k = d = 4 or 5 use the label row of
the table. At k = 6 one would need s = 0, meaning
three repeated anchors, again excluded by the label row.

Thus s ≥ 2. The only possible cases have d = 4 or 5
and equality throughout. In particular I = 3 and J = 0,
so there are three twofold rays and **every disjoint
row pair has a contact**.

If a row contains all three repeated rays, all three are
leaves in the argument of 056bp12 §1. Each needs a row
extra, meaning a perpendicularity outside the geometric
bases. Each gives a surplus loss, including any anchored
leaf by its mate edge to a second repeated ray between
their respective other rows. At most one repeated ray
is anchored in this case. This gives s ≥ 3.

If some row contains two repeats but none contains
three, delete the row with two and if necessary one
row of the third repeat. At least seven disjoint rows
remain. A triangle across three of them would be
another geometric basis and so contain three repeated
rays, impossible. The complete contact graph on these
seven contradicts
[057f](../frame-cliques/057f-almost-all-contacts.md).

Thus the three repeats are isolated. We have p = 1.
Let E count distinct row contacts. As the d−1 distinct
anchors at v are pairwise nonperpendicular, each costs
at least one such contact, so

    31−d ≤ m ≤ E − (d−1),       E ≥ 30.

Among the 33 witnesses at most three are duplicates.
Each repeated ray needs an extra costing at least one
duplicate. An extra between repeats costs three by
itself. Hence each repeat hits exactly one private row
ray by an extra, with no extras between repeats.

By [026b](../flat-winners/026b-no-38.md), between two
of these groups of two rows, at most three contacts
can join private slots. Since all four row pairs have
contacts, one of the repeated rays must hit a private
slot of the other group. Direct an arrow that way.
There are three groups and each has just one outgoing
extra, so the arrows form a directed three-cycle.

[three_arrows.cpp](three_arrows.cpp) labels the cycle
0 → 1 → 2 → 0. The incoming arrow at each repeat hits
the first private slot of its first row. The remaining
27 row pairs must have contacts between private slots.
Branch on one such pair having fewest options. Refuse
a new triangle or square and use the fresh private slots
of each row in order. This visits **668 nodes** and
has no completions.

## 3. Two wings

There are eight rows and two excess occurrences.
A threefold repeat would give I = 3 and s = 2,
impossible by the table. Let x,y be the two twofold
rays. They either share a row or have disjoint row
sets. Each needs a row extra, by the leaf or isolated
argument. Write D for the number of duplicate witnesses.
Thus D ≥ 2 and E = 26−J−D. In the shared case the
mate edge xy is also counted in E since the other
rows of x and y are disjoint.

Each distinct anchor at v costs one contact from E.
In the shared case a repeated anchor costs **two**,
its required extra and the mate edge xy. Put a = 1
in the shared case, a = 0 otherwise. We obtain

    L + d − (1−a)p ≤ 26 + c − J − D.

The left hand side is at least 30 for a = 1 and at
least 29 for a = 0. Indeed use k = d+1, p ≤ min(2,⌊d/2⌋)
and the stronger label row at d = 4, p = 2. Therefore

    5+a ≤ c−J ≤ 6,       2 ≤ D ≤ 2 + (c−J) − (5+a).

### Finite check

[wing_density.py](wing_density.py) marks each row by
0, r or s' according as it has neither of those anchors
or has the indicated one. Two intersecting rows with the
same nonzero mark must use their common ray as anchor.
Conversely anchoring the common ray marks both rows.
The program forms all miss sets of size J under the
displayed bounds, imposing the representative-row
miss test in §1. It quotients first the marks, then the
misses under the stabilizer, using all row symmetries
preserving the shared or disjoint shape and interchange
of the two wing mates.

[wing_density.cpp](wing_density.cpp) numbers the repeated
rays 0,1, the private row rays 2 through 21, the other
wing 22,23,24, and the omitted wing 25,26,24 with
u = 24 and v = 25. For the 25 vertices of the rows
and other wing, put in the required bases and marked
contacts. Ignore any contacts at u, which can only
relax geometry and are irrelevant to colouring at u zero.

1. Fill every nonmissing disjoint row pair with its
   contact. In the shared case put in the witness of
   xy first. Each row extra consumes all pairs of rows
   containing its two endpoints and uses one less than
   that many duplicate witnesses. Reserve a duplicate
   for each repeat still without an extra. Use the same
   triangle, square and fresh-slot rules as in §2.
2. Keep covers giving both repeats a row extra, then
   require an extra at each private slot. Apply
   [squared-cosine intervals](../squared_intervals.hpp)
   at depth one on the 25 vertices.
3. Enumerate the possible nonempty sets of anchors at v.
   They avoid the other wing anchors, have at most five
   occurrences, and no two can be adjacent or already
   have a common perpendicular. Subtract the distinct
   contact degrees of these anchors from E+c and demand
   at least L. No edge is subtracted twice.
4. Discard if the eight rows can be coloured avoiding
   the anchors at v together with those at r, or those
   at v together with those at s'. This would extend by
   selecting the corresponding two mates at u zero.
   Add the omitted wing and the anchors at v. Test for
   squares and apply the same interval checker at
   depths 1, 8, 34, 64, stopping at first refutation.
   Unknown contacts at the last mate are unnecessary.

Here are the counts, grouped by shape and c−J. Covers
include the extra requirement on both repeats. The last
four columns count survivors of the 25-vertex intervals,
qualifying anchor sets in step 3, graphs reaching the
27-vertex intervals, and graphs left after those tests.

| a | c−J | Forms | Nodes | Covers | Private OK | 25 | Anchors | 27 | Left |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 5 | 572 | 3,456,424 | 24,118 | 23,502 | 224 | 10 | 6 | 0 |
| 0 | 6 | 40 | 683,307 | 3,800 | 3,685 | 24 | 0 | 0 | 0 |
| 1 | 6 | 40 | 919,971 | 2,004 | 1,972 | 36 | 0 | 0 | 0 |

Run here with assertions enabled. The last command took
about eleven CPU seconds. Its output gives form index,
a, c−J, c, the seven counts from Nodes through Left and
cumulative CPU time.

    g++ -std=c++17 -O3 -march=native three_arrows.cpp -o /tmp/arrows
    /tmp/arrows
    g++ -std=c++17 -O3 -march=native wing_density.cpp -o /tmp/density
    python3 -B wing_density.py | /tmp/density

All cases contradict two available repairs. In particular
the application of 056bp12 to deleting two source bases
also holds with n−27 private slots in the deleted bases.
