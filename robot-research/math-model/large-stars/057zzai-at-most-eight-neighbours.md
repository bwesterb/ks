# Four forced ones on 25 real rays imply degree at most eight

**Theorem, computer-assisted.** Suppose a colourable family of
at most 25 distinct real rays in dimension three forces four
ones. Impose all perpendicularities and all geometric bases.
Every ray has **at most eight neighbours**. A fourfold ray
therefore has no perpendicularities outside its bases.

For the exceptional order-31 matching partition of
[072c](../rigid-pieces/072c-splitting-rigid-pieces.md), the
four marked boundary rays in the group of 25 would be the
only possible degree-nine rays in the entire system.

Use the notation and proof of
[057zzah](057zzah-at-most-nine-neighbours.md) throughout.
By that result and [057zzw](057zzw-four-forced.md) we need
check only degree nine at order 25. This note uses neither
the three-forced search at order 24 nor the eleven-base
four-forced search at order 25.

## 1. Fifteen active rays

Fix v of degree nine. Its neighbours H are horizontal, the
other fifteen rays apart from v are active. None of H is
among the four marks F by [037](../prescribed/037-horizontal-choice.md).
The r bases at v use 2r mates and leave 9−2r unpaired
horizontals. Each mate has at least one active neighbour
and each unpaired horizontal has at least three, all these
neighbour sets being disjoint. Thus 3 ≤ r ≤ 4.

A basis away from v is an active triple or an active pair
with a horizontal label. These give contexts on the active
rays. There are k pairs, on disjoint endpoints. As in 057zzah
each unpaired horizontal labels at least one pair, and at
least two distinct labels occur.

* For r = 3 the minimum horizontal contact count is fifteen.
  Thus the three unpaired horizontals each label exactly one
  pair and no mate labels a pair. This gives k = 3.
* For r = 4 the minimum is eleven. Each pair beyond the
  first at the unpaired horizontal costs at least one of
  the four remaining contacts. So does each pair at a mate.
  Hence 2 ≤ k ≤ 5.

We may select v and give zero to all of H. Otherwise the
fifteen active rays, their contexts and all active contacts
give a minimum pointed obstruction by
[028b](../active-audit/028b-context-search-and-rigidity.md).
The four horizontal completions and v are present, giving
the 20-ray system of
[051e](../connectivity/051e-integer-forced-zero.md).
By [051h](../connectivity/051h-five-more-rays.md) adding
the remaining five rays could not force even one mark.

As in 057zzah, every active selection contains at least
five rays and at least three common marks. The total T of
bases is at least eleven by
[057zzx](057zzx-five-selected.md).

## 2. One deletion at a private endpoint

As in [057zzah §§3–5](057zzah-at-most-nine-neighbours.md),
generate the contexts, add active edges by branching on
keeping or blocking each current selection and check the
remaining horizontal incidences and possible active edges.
At the handover between the two searches intersect **all
current selections** to recover a superset of the possible
active marks on the branch. This is safe because at a
terminal graph the carried set P is contained in every
current selection. The intersection is determined by the
graph and its pair list, so it remains valid after duplicate
suppression even if the carried P differs between histories.

Assign the groups of active contacts at unpaired horizontals
first. When one of these has a single pair, check in advance
that a third contact is available. If just three possible
active marks remain, v must itself be forced. This allows
the following additional test.

Suppose every mate of v has degree at most four, and h is a
mate labelling a pair x,y in which x occurs nowhere else
among the contexts. **The mate opposite h must also label
a pair.** Indeed delete x. All r bases through v remain,
so [057zzh](057zzh-two-wings-suffice.md) permits a colouring
with v zero. Restore x at zero. If the basis x,y,h is
missed, y and h are both zero and the mate opposite h is
selected. If that mate labels no pair, turn it off and
select h instead. Its only active neighbours are x and y,
so this succeeds and contradicts v being forced.

## 3. Restrictions in the fourfold case

Complete the r = 3 check first. Thus a degree-nine ray must
have multiplicity four. Use this degree cap on active rays
in the r = 4 run.

Call a ray j excluded from zero forcing if the following
necessary tests fail. Such j cannot be perpendicular to
a mark. Write r(j) for its multiplicity. For j to be forced
zero we need

    r(j) ≤ T−9

by [027c](../zero-arcs/027c-nine-required.md), dropping
the bases at j and trying to select j. In case of equality
there are exactly nine bases left on their union. This union
contains every geometric basis on its rays, since the omitted
bases contain j. For every neighbour i of j put

    dᵢ = r(i) − [i and j share a basis].

The following are necessary.

* At most one mate of j is private. Otherwise omitting j
  and at least two private mates leaves at most 22 covered
  rays, contrary to [056bz](../base-types/056bz-nine-on-twenty-two.md).
* All dᵢ ≤ 2 by
  [056bp10](../base-types/056bp10-no-threefold-horizontal.md).
* Their sum is at most six by
  [056am](../base-types/056am-two-full-triples.md). Indeed
  a basis away from j meets at most one neighbour of j.

Apply these tests on the active base data already known.
For any horizontal j the equality case is impossible since
v itself contributes at least three. In particular at T = 11
no horizontal label of multiplicity at least two can be
perpendicular to a mark. At least one mate is a label, so
**v is not forced** at T = 11. All four marks must then be
active. Only the single unpaired horizontal can label a pair
containing a mark, and then only if used once. At least three
marks therefore lie outside all pairs and need at least three
active triples. Impose these restrictions on the row tests
at T = 11.

## 4. Verification

The [active search](degree_at_forced.cpp) and
[horizontal search](place_horizontals.hpp) include the
earlier runs of 057zzah. From this directory use C++20 with
assertions enabled. The renamed old entry point may generate
a warning.

    g++ -std=c++20 -O3 -march=native degree_at_forced.cpp -o /tmp/forced-degree
    /tmp/forced-degree 15 3 3
    for k in 2 3 4 5
    do
        /tmp/forced-degree 15 4 "$k"
    done

The counts use the conventions of 057zzah §6. The first
table gives active inputs, search nodes, terminal graphs
before relabelling and those passing to the second search.

| r | k | Inputs | Nodes | Terminal | Passed |
|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 7,021 | 1,809,902 | 281,943 | 112,343 |
| 4 | 2 | 2,742 | 45,487 | 542 | 63 |
| 4 | 3 | 7,049 | 1,716,525 | 250,017 | 97,253 |
| 4 | 4 | 10,788 | 17,602,555 | 4,993,681 | 1,930,492 |
| 4 | 5 | 8,147 | 65,374,225 | 21,914,698 | 5,192,129 |

The second table counts completed matchings of the mates,
those passing the first test of 057zzah §5, those reaching
the recursive check and those left.

| r | k | Matchings | First test | Recursion | Left |
|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 3,109 | 80 | 0 | 0 |
| 4 | 2 | 11,754 | 9 | 0 | 0 |
| 4 | 3 | 13,611,698 | 227,308 | 204 | 0 |
| 4 | 4 | 188,916,915 | 4,050,429 | 28,014 | 0 |
| 4 | 5 | 87,024,070 | 1,250,895 | 39,154 | 0 |

The five runs used about 919 CPU seconds together on one core.
