# Two ordinary rays can both receive zero on nine geometric bases

Use distinct real rays in dimension three with exactly nine
geometric bases. Impose every perpendicular pair and require
one selection per basis. Let R be the union of the bases.

**Theorem, computer-assisted.** Any two distinct members
A,B of R with total multiplicity at least **four** can
simultaneously receive zero.

The new case is two ordinary rays, meaning two occurrences
each. For a threefold use
[056by8](056by8-threefold-and-another-ray.md). For five or
more occurrences the result for nine listed bases,
[056by4](056by4-five-pairs-on-two-labels.md), still applies.
Here the geometric restriction is important.

## 1. Applications

* If selecting a prescribed ray X is impossible on these nine
  bases, and at most two covered rays are perpendicular to X,
  those two have total multiplicity at most **three**. Indeed
  giving them zero permits selecting X. The statement concerns
  adjoining X with its perpendicularities, without adding bases.
* Suppose instead ten geometric bases force an ordinary ray
  u to one. In a basis missing u let x be a private slot. If
  its only perpendicular neighbour outside the basis other
  than u is z, that z is private too. Otherwise remove the
  basis and prescribe u and z zero. If the omitted basis
  is missed add x. In either case this gives u zero. With
  no such neighbour the same argument works using any second
  ordinary ray if present, or just
  [057c](../type-costs/057c-one-and-two-terminal-table.md).
* In a ray-critical KS family with twelve geometric bases
  use the predecessors of
  [056bh](056bh-cubic-arrows.md). Take two nonmutual targets
  with distinct predecessor pairs. Outside the union of
  their pairs there are nine bases, precisely the geometric
  bases on the remaining rays, since each deleted basis
  contains a private source. The targets must both occur
  there and have total remaining multiplicity at most three.
  Indeed otherwise 057c or the present theorem contradicts
  056bh §2.

The predecessor bound shortens the proof of
[056bx](056bx-predecessor-triangles.md) at 29 rays.
For a triangle use §§1–2 there up to the fact that the three
targets are ordinary and at most one occurs in a deleted
basis. The other two retain four occurrences between them,
a contradiction. For a three-edge star use the start of §5
through the conclusion that all three ordinary targets lie
outside the star bases. Again any two give a contradiction.

Two additional consequences use the same theorem.

* In [056bx2 §2](056bx2-incoming-at-an-ordinary-ray.md),
  the two targets y,z retain all their occurrences in the
  nine bases. Thus **r(y)+r(z) ≤ 3**. In particular at least
  one of the two targets is private.
* Still at twelve geometric bases, suppose v occurs twice
  with four private mates and just two extra neighbours y,z.
  If r(y)+r(z) ≥ 4, **neither can be the target of an arrow**.
  Indeed let a private cubic x point to y, meaning its unique
  neighbour outside its basis is y. It cannot be perpendicular
  to v since x,v,y would form a basis. Its own basis cannot
  contain z, since otherwise x and v would be common
  perpendiculars of y,z. Delete the basis of x and both bases
  of v. All three have private slots. The nine remaining
  geometric bases retain y,z with their full multiplicities
  and allow them both zero. Then v and x can restore the
  deleted bases, a contradiction. The same applies to z.

## 2. Four pairs

Suppose no colouring gives A,B zero, with both ordinary.
Follow 056by8 §1. Their common perpendicular X is absent
from R and cannot be selected. In particular A,B share
no basis. The four bases through A,B give binary pairs
when setting the two labels zero. Each pair's two other
slots are leaves. The five other bases give rows of three
slots. Every slot other than the two labels stays eligible,
even if perpendicular to X.

By [056bz](056bz-nine-on-twenty-two.md) there are at least
23 rays in R. The 23 eligible slots therefore have repetition
excess at most two. The formal slot reduction of 056by8
applies verbatim. Keep an inclusion-minimal set of contacts
between slots of disjoint original bases preventing selection
of one slot per pair and one per row. Every slot needs a
contact and every contact needs a witness violating only
that contact. The three-base test of 056by8 §1 holds, and
in particular the formal graph has no triangle of contacts.

## 3. Changes to the four-pair calculation

Use the [same row generator](four_pair_orders.hpp),
[search](four_pair_search.hpp) and [sign equations](four_pair_signs.hpp)
as in 056by8, setting STAR to two. The following are the
changes from its §§2–4.

1. Use two ordered exponents at each label. The four digits
   of the key now form a two by two matrix K, in row order.
   Simultaneous reversal gives the rotated matrix with each
   digit d replaced by 4−d. This leaves 38 representatives.
   Interchanging the labels gives the transpose with the
   same digit replacement. Using both operations leaves
   **26** representatives. Odd digits count precisely the
   contacts across the two groups of pairs.
2. In projections around either label a quarter turn now
   advances two positions. A row has at most two hits at
   either label, so no complete three-hit list is possible.
3. For each pair and each side there is an available repair
   if at least one leaf has no blocker on that side. Use
   [056by6](056by6-common-azimuths.md) for multiplicities 2+2.
   With no repair require at least six retained contacts.
   With one require seventeen. With two or more require
   twenty-eight, raised to **twenty-nine** if two pairs
   at one label allow repair on the same side. At most
   two different pairs can allow repairs by 056ae.
4. In the bounds on the contact degrees, every leaf adds
   one for the other basis through its own label. The tests
   on five rows, witnesses, projections and signs are
   otherwise unchanged.

These are the older numerical bounds used in the run.
The later [056by10](056by10-stronger-shared-gaps.md)
excludes two repairs here independently.

At a cover make the identifications needed to resolve
squares as in 056by8 §4 and apply
[squared-cosine intervals](../squared_intervals.hpp).
Use the same cache and sorted-vertex interval tests
through depth 34. On remaining graphs repeat with depths
48, 64, 96 and 128 as needed in the original slot order
after identifications.

## 4. Reproduction

Run the [new driver](two_pairs_each.cpp) from this directory
using GCC with C++17 and 128-bit integers. Keep assertions
enabled.

    g++ -std=c++17 -O3 -march=native two_pairs_each.cpp -o /tmp/two-each
    /tmp/two-each

Two optional arguments specify the inclusive range of keys.
Output columns match 056by8 §5, except the last now counts
graphs reaching the further tests in original order.
The driver checks that all of these are refuted.

| Cross | Keys | Trials | After five rows | Nodes | Covers | Before cache | Tested | Deeper | Beyond 34 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 9 | 45,878,095 | 45,878,095 | 576,798,542 | 13,458,433 | 6,461 | 1,633 | 6 | 0 |
| 1 | 10 | 58,512,440 | 58,511,733 | 3,910,688,178 | 119,787,114 | 525,846 | 193,061 | 4,629 | 34 |
| 2 | 6 | 42,554,206 | 42,549,066 | 8,756,261,253 | 256,032,325 | 4,601,924 | 812,481 | 22,371 | 122 |
| 3 | 1 | 2,897,613 | 2,896,997 | 2,121,548,828 | 63,811,542 | 2,633,113 | 274,651 | 1,668 | 0 |
| All | 26 | 149,842,354 | 149,835,891 | 15,365,296,801 | 453,089,414 | 7,767,344 | 1,281,826 | 28,674 | 156 |

In the original run the 156 graphs left after depth 34
were checked in a separate pass, with 149 refuted at
depth 48 and seven more at depth 64. All were refuted.
The total cost was about 4.3 CPU hours. The driver now
checks these graphs immediately as they arise.
