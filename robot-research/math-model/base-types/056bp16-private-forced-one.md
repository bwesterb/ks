# A private forced one gives at most one repair, at every order

Use ten geometric bases on a union R of distinct real
rays in dimension three. Require one selection in each
basis and at most one on any perpendicular pair.

**Theorem, computer-assisted.** Suppose u occurs just once
and is forced to one. Prescribe either mate v at one
and omit the basis through u. On the other nine bases
there is **at most one available repair** in the sense of
[056ae](056ae-blockers-on-both-sides.md). This applies at
every order and with the discards of
[056bp15](056bp15-twenty-seven.md).

Thus orient the rays nonorthogonal to v towards v. All
but possibly one binary pair have blockers on both
sides of their plane at each endpoint. Even in the
exceptional pair, both endpoints have blockers on a
common side.

The new cases are 28, 29 and 30 rays. At 29 the boundary
case needs two reflected bases and an active problem in
which **all 27 contacts are necessary**. A short
combinatorial check rules this out.

## 1. Counting the contacts of nine rows

Write n = |R|. The mates of u are private by
[027c](../zero-arcs/027c-nine-required.md). By
[056bq](056bq-ten-forcing-one.md) n ≥ 25. At 25 the
ray u cannot be private by
[056bp12](056bp12-one-repair-per-mate.md). At 26
and 27 use [056bp13](056bp13-two-repairs-at-five-pairs.md)
and 056bp15. Hence take 28 ≤ n ≤ 30.

Call the nine bases missing u the rows. A disjoint
pair of rows witnesses at most one contact, a
perpendicular pair across them. As in 056bp15 §1,
every slot must participate in a contact with a
disjoint row. Count the following in the full geometry.

* r = 30−n is the excess number of occurrences on the
  rows. I counts intersecting pairs of rows.
* J counts disjoint pairs of rows missing a contact.
* D counts duplicate witnesses beyond the first per
  contact. Thus E = 36−I−J−D is the number of distinct
  row contacts.
* d is the number of slots anchored at v, meaning
  perpendicular to it. Each anchor occurs at most twice
  by [056bp10](056bp10-no-threefold-horizontal.md).
  Let p count the repeated anchors. There are d binary
  pairs and d−p distinct anchors.

The anchors are pairwise nonperpendicular. Otherwise
there is a second geometric basis at v. Removing them
therefore removes at least d−p distinct contacts.
Suppose there are two available repairs. Use the costs
L of 056bp15 §1 for the number m of retained active
contacts. We have

    E ≥ m + d − p ≥ L + d − p ≥ 30.

Indeed p ≤ min(2,⌊d/2⌋) and we have the following
bounds. At p = 2 use the higher L from 056bp15 at
d = 4,5.

| d | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| L | 32 | 30 | 29 | 27 | 26 | 27 |
| Minimum L+d−p | 33 | 31 | 31 | 30 | 30 | 31 |

Equality E = 30 requires p = 1 and d = 4 or 5. Each
distinct anchor then participates in exactly one
contact. Every active contact is retained, and deleting
any one of them must permit a selection. Indeed active
contacts across these rows are all outside the geometric
bases whenever each row has at most one repeated ray.
In that case a deletion would preserve the two available
repairs, requiring m ≥ L again if impossibility persisted.
We use this criticality only at n = 29.

There is no orthogonal triangle assembled across three
disjoint rows. Such a triangle would itself be one of
the geometric bases and its three slots would all
repeat, exceeding r.

At n = 30 the rows are disjoint, so E ≤ 30 by
[057i](../frame-cliques/057i-nine-disjoint-bases.md).
This contradicts p = 0.

We use two further consequences of the earlier
real-geometry checks. Seven disjoint rows miss at least
one contact, and eight miss at least three, by
[057f](../frame-cliques/057f-almost-all-contacts.md).
In either equality case **any additional basis makes
at most five contacts to the old rows**, counting
contacts only to disjoint rows. This is the enumeration
in [057h §3](../frame-cliques/057h-two-missing-contacts.md)
for seven and the candidate counts of
[057k](../frame-cliques/057k-eight-frames-and-four-more.md)
for eight. In particular
[eight_exact.py](../frame-cliques/eight_exact.py)
checks the counts 1451,117,7 at three, four, five in
the family with two old perpendiculars on one slot and
a contact on another. The other families have at most
three. These are geometric statements independent of
any uncolourability hypothesis in the applications of
those papers.

## 2. Two excess occurrences at n = 28

If one ray occurs three times, I = 3. It needs a row
extra by 056bp12 §1, giving D ≥ 2. Since this ray
cannot be anchored, p = 0. Deleting two of its rows
leaves seven disjoint rows, so J ≥ 1 and E ≤ 30,
impossible at p = 0.

If two repeated rays share a row, delete it to leave
eight disjoint rows. This gives J ≥ 3. Both repeated
rays need an extra outside all bases, giving D ≥ 2,
so E ≤ 36−2−3−2 = 29.

Thus there are two disjoint groups of two rows, each
group through its own repeated ray, and five singleton
rows. Here I = 2 and D ≥ 2, so J ≤ 2. Select one
row from each group and the five singletons. If these
seven miss just one contact, each of the other two
rows has six disjoint old rows and can hit at most five
by §1. This would give at least three misses. Thus
every such choice has two misses, which must both be
among the five singletons. In particular D = 2.

There are only two shapes for the misses, according as
they have a row in common or are disjoint.
[one_wing_density.cpp](one_wing_density.cpp) uses the
exact cover of 056bp15 §3 for these two shapes. Fill
each required pair of rows with a contact. An extra
consumes all pairs of rows containing the two endpoints.
Reserve a duplicate for each repeat still requiring
an extra. Try the row pair with fewest options first,
forbid new triangles and squares, and name fresh private
slots in order. Require all slots to participate and
use [squared-cosine intervals](../squared_intervals.hpp)
at depths 1, 8, 34, 64, stopping at first refutation.

| Miss shape | Nodes | Covers | All slots | After intervals |
|---|---:|---:|---:|---:|
| Common endpoint | 2,829,491 | 320 | 320 | 0 |
| Disjoint | 4,139,071 | 1,664 | 1,664 | 0 |

## 3. One excess occurrence at n = 29

Write X₀,X₁ for the rows through the repeated ray x.
The remaining seven rows are singletons. Now I = 1 and
D ≥ 1, so J ≤ 4. Deleting either X leaves eight disjoint
rows. They miss at least three contacts. If exactly
three, the deleted row has seven disjoint old rows
and at most one miss among them, contradicting §1.
Thus J = 4, all among singletons, D = 1 and E = 30.
Each singleton has at most two misses. Otherwise put
it and X₁ aside. The remaining seven would have at
most one miss and X₁ would hit six of them.

By §1, x is anchored at v and d = 4 or 5. Each distinct
anchor has just one contact. Write X₀ = (x,U₀,U₁)
and X₁ = (x,V₀,V₁). The one extra at x hits a singleton
Z at a slot z. No private anchor at v lies in X₀,X₁
or Z. In the first two rows and at z this follows from
nonperpendicularity of anchors. Each other slot of Z
already has z as common perpendicular with x.

Each of the other six singletons has contacts to both
X rows. They use distinct slots of the singleton since
the common perpendicular of any Uᵢ,Vⱼ is x. Write
the singleton as (a,b,c) in the order

    a ⟂ Uᵢ,        b ⟂ Vⱼ.

Call (i,j) its two indices. Only c can be an anchor
at v, as a and b already have common perpendiculars
with x.

### Two reflected rows

Here is a specialization of the projection argument
of [056by2 §2](056by2-separated-stars.md). All
singletons of the indicated form with c perpendicular
to v have the **same two indices**, and there are at
most two such rows.

Project onto x⊥. The projected lines of a,b,c are
perpendicular within that plane to Uᵢ,Vⱼ,v respectively.
None vanishes, and all three projected lengths are
positive. For a line of angle θ in x⊥ put
P(θ) = (cos 2θ, sin 2θ). The three P vectors of the
projected lines, weighted by the squared projected
lengths, sum to zero. This follows by restricting the
identity decomposition of the orthonormal basis to x⊥
and taking the difference of the diagonal entries
and twice the off-diagonal entry.

The two U choices give two opposite P vectors. The V
choices give another opposite pair linearly independent
of the first. The third P vector is fixed. The negative
of that vector has a unique expansion in the first
two directions, determining both signs and the ratios
of all three weights. Their sum is two. Thus the
indices and projected lengths are fixed. Fix signs
of the projected vectors. All three components along
x are nonzero since only Z meets x perpendicularly
outside the X rows. Their pairwise products are fixed
by orthogonality. This leaves only simultaneous reversal
of the three components, a reflection in x⊥.

The d−2 private anchors therefore force **d = 4** and
two reflected rows A,A'. Between these rows a contact
cannot touch either a, since both meet the same Uᵢ.
Indeed their two a slots cannot be perpendicular by
the geometric basis count, and an a hitting any other
slot opposite makes a square. The same holds for b.
The two c slots are anchors at v and cannot meet.
Thus A,A' give one of the four misses.

### A last restriction on the indices

Among rows with the same first index, three cannot all
contact one another. Otherwise take the pole Uᵢ.
Deleting a from each row leaves a pair whose plane
contains the pole. Contacts among those rows avoid
the deleted slots as above. The pair (V₀,V₁) also
spans the pole and has contacts to all three via b.
These four pairs contradict the four-clique bound of
[027b](../zero-arcs/027b-eight-contexts.md). The same
restriction holds for the second index.

## 4. Criticality check

Number X₀,X₁,Z,A,A' as rows 0 through 4.
[mirror_anchors.py](mirror_anchors.py) forms the other
three misses under the degree bound of two, up to
permutations of rows 5 through 8 and swapping A,A'.
In [mirror_anchors.cpp](mirror_anchors.cpp) set the
indices of A,A' to (0,0) by swapping the two U and
the two V slots as necessary. Try all other indices
up to swapping the two X rows. Both values must
occur in each position because all U,V slots require
a row contact. Impose the last restriction of §3.

There are 17 remaining contacts among singleton rows.
Fill them as in §2, here also keeping v and its three
known perpendicularities. Cap the two anchored c
slots at one row contact each. The two free slots
of Z are symmetric until first use. Check participation
of all private row slots.

Test selection on the rows after removing the three
anchors. On failure require every active contact to be
necessary, as proved in §1. Since every active slot
is private here, deleting a contact permits a selection
exactly when one can select both endpoints and solve
the other seven rows avoiding all their neighbours.
Use direct recursion choosing the row with fewest
remaining options.

| Miss sets | Index patterns | Nodes | Covers | All slots | Fail selection | All contacts necessary |
|---:|---:|---:|---:|---:|---:|---:|
| 34 | 380 | 33,651,554 | 15,970,051 | 15,316,414 | 8,559,897 | 0 |

This resolves n = 29. No interval tests are needed there.

### Reproduction

Run in this directory with assertions enabled. Both
programs together took about seven CPU seconds. The
first prints the shape index and its four counts. The
second prints the miss-set index and the six counts
from Index patterns onwards. Both append cumulative
CPU time.

    g++ -std=c++17 -O3 -march=native one_wing_density.cpp -o /tmp/one
    /tmp/one
    g++ -std=c++17 -O3 -march=native mirror_anchors.cpp -o /tmp/mirror
    python3 -B mirror_anchors.py | /tmp/mirror
