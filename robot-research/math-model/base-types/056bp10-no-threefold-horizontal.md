# A forbidden pole on nine geometric bases has no threefold neighbour

Use exactly nine geometric bases on a finite union R of
distinct real rays in dimension three. Require one selection
per basis and at most one on each perpendicular pair. Let
v be any ray, imposing just pair constraints when adjoining v.

**Theorem, computer-assisted.** If v cannot receive one,
**every member of R perpendicular to v occurs at most twice**.
Equivalently, if a plane through the origin contains a covered
ray of multiplicity at least three, all covered rays in that
plane can simultaneously receive zero.

In [056by8](056by8-threefold-and-another-ray.md) the zero
prescription could include one other ray. Here it can include
an arbitrary number in the plane. The earlier listed-basis bound of
[056bo](056bo-four-pairs.md) rules out four occurrences.
Here we require all geometric bases on R.

For example, consider **any** KS family with T geometric
bases. Delete T−9 bases by taking the union R of the other
nine. Suppose each deleted basis has a private slot, and
in every deleted basis one can choose such a slot with the
choices pairwise nonorthogonal. Let M be the union of their
neighbour sets in R. If M is coplanar, its plane cannot
contain a ray of R occurring three times in the remaining
bases. Otherwise give M zero by the theorem. Restore the
chosen private slot of each missed basis and give remaining
rays zero. This also applies if the threefold itself is
outside M. Compare the size restriction
[056bz](056bz-nine-on-twenty-two.md) on the same deletion.

## 1. Six bases supplying all the blockers

Use [056bp9](056bp9-no-extra-at-a-threefold-label.md).
Suppose v is impossible at one and x ⟂ v occurs three times.
After dropping all horizontals, the rays perpendicular to v,
there are k = 5 or 6 binary pairs, the other bases remaining
full. Three pairs have label x, the rest have distinct private
labels. The six other rays in the three pairs at x, called
partners, are all private. They are the only active rays
perpendicular to x. Here active means nonorthogonal to v.

Call the six bases outside the x pairs the donors. Retain the
within-basis constraints and an inclusion-minimal set of other
perpendicular pairs of active rays still preventing selection
at v. Keep the notation of 056bp9. An active donor ray gets
a **tag** if one of its retained neighbours is a partner.
There is at most one tag by uniqueness of the common
perpendicular with x.

Let q be the repetition excess of the active donor slots,
t the number of distinct tagged rays, and m the number of
distinct retained contacts, each requiring occurrences in
disjoint bases. Then the active rays number N = 27−k−q, and

    m ≤ t + 15−q ≤ 36−k−2q.

Indeed the donors have 21−k active slots. A tag gives exactly
one contact. Every other contact needs a disjoint donor pair,
which supplies at most one. At least q donor pairs intersect
since two bases meet at most once.

Count repairs as in [056ae](056ae-blockers-on-both-sides.md).
A pair admits a repair on a given side if one of its endpoints
lacks a directed blocker on that side. Every endpoint has a
blocker and at most two pairs can admit repairs. Write f for
the number of repairs at the x pairs and e for the number
at other pairs.

| Available repairs used | Minimum m at k = 5 | Minimum m at k = 6 |
|---|---:|---:|
| One at x | 19 | 16 |
| One at another pair | 24 | 21 |
| Two at x | 29 | 27 |
| One at x and another elsewhere | 34 | 31 |
| Two away from x | 39 | 36 |

Use the threefold table of
[056by10](056by10-stronger-shared-gaps.md). For a,b marks on
the two sides at x and c at other labels, the remaining gap
sum in its formula is

    G(3−a) + G(3−b) + (2(k−3)−c) G(1).

Take the smaller result for two marks at x on the same or
opposite sides. The entry 27 uses the further bound
[056by §2](056by-six-pairs-in-two-planes.md), as in 056bp9.
The checker below repeats the small integer calculation.

Thus e ≤ 1 and if e = 1 then f = 0. If f ≤ 1, the three
pairs need at least ten differently directed tagged rays,
as in 056bp9. If f ≥ 2, the displayed contact bound gives
t ≥ 14+q at k = 5, respectively t ≥ 12+q at k = 6.
In particular **N ≥ 16**, with at most six distinct untagged
active donor rays.

## 2. Patterns of tags

Project towards x as in 056bp9. Rank the residues modulo 90°
in x⊥ from the reference perpendicular to v, using the
three pairs of partners for ranks 1 to 3. Take v along the
positive second axis. Code a direction by rank plus four
times its quadrant. A tagged ray projects onto the line
perpendicular to its tag. At each rank from 1 to 3 name the
tags so that the first uses quadrants 0,2 and the second
uses 1,3. Directions in quadrants 0,1 supply one side at x
and the others the opposite side.

In a donor pattern use the exact code for every tagged
slot, and a blank for every untagged active slot. Use 0
or 8 for a horizontal label, with the additional possibility
of a label perpendicular to x. In that case both active
slots are blank, projecting oppositely along the line of v.
There is at most one such donor. In every other donor
require all known directions to be pairwise separated by
strictly more than 90° and strictly less than 180°.

Sort the active slots in each pattern, and sort the binary
and full donors separately. Forbid a repeated pattern with
no blanks, since the directions determine the basis by
[056bp8 §3](056bp8-threefold-label-cost.md).
Identify simultaneous reversal of all directions and
reflection about the reference axis, including the induced
permutation of ranks. These use just the choices of signs for
the reference and v.

Every partner needs its own tag present. At least one x pair
must have both sides supplied at both partners by 056ae,
so we need at least eight different tag codes. During pattern
generation count how many of the six pair sides at x are
already supplied at both partners. One remaining slot can
add at most one. If fewer than five are possible, then
f ≥ 2, and the corresponding lower bound on m must fit the
number of tag occurrences plus remaining slots plus 15−q.

Next assign ray identities to the active donor slots, using
the next new name or any earlier name of the same code in
a different donor. This includes identifying blanks with
other blanks. Require exactly q repetitions. Apply the bound
on m with the actual t. Use the same positions and projected
separation tests on blanks as for the spares in 056bp9,
now with 32 positions and a quarter turn of eight.

## 3. Determining the other repair sides from this projection

Take a binary donor (z,i,w) with label z. To test sides at
i, let j be a blocker there. Orient i,w towards x. Orient j
towards v. For [a,b] = det(a,b,x), unit representatives give

    [w,j] = (j·z) [w,z].

Indeed j lies in the span of z,w. The determinant [w,z] is
nonzero since i has positive x component. Also j·z is
nonzero as j cannot be w. At the opposite endpoint w the
corresponding factor [i,z] has the opposite sign, since
both i,w were oriented towards x.

Thus to compare the sides supplied at both endpoints,
use the signs of [w,j] at i and the **negatives** of [i,j]
at w. These signs require only the projection directions.
Before comparing, the sign for j oriented towards x needs
reversing if its projection points into the half-plane
opposite v. For j a partner, start with either choice of
its direction, obtained by a quarter turn from any one
of its tagged rays, and apply the same reversal rule.

For each sign the checker tries all remaining positions of
the two rays involved. A directed difference of zero or a
half turn is impossible at exact codes. For an open gap
compared with itself or the antipodal gap allow both signs.
Every other sign follows from the cyclic order. Intersect
the two possible side sets at the pair. Every absent side
requires a repair. Overestimating the sets can only lower
the resulting bound on e.

## 4. Finding the remaining contacts

Use the covering argument of 056bp9 §3 with all six donors.
The three x pairs have no repeated partners here, so all
tag witnesses are of its first kind. An independent choice
covering the six donors extends if no x pair has both
partners blocked. Branch on a shortest unmet list of
further contacts preventing such an extension. Require a
witness of necessity for every tag and every chosen further
contact, and enforce the same square, triangle and projection
tests as in 056bp9.

At a cover compute m from the tags, the added contacts
and any within-basis active pairs that also have occurrences
in disjoint donor bases. Use the lower bounds of §1 at the
actual f and the lower bound of §3 on e. Count a blocker
at a binary endpoint only if it has an occurrence disjoint
from that particular binary basis.

Compare full adjacency matrices after reordering as in
056bp9. For the [interval test](../squared_intervals.hpp)
include v and all required horizontal labels. Order vertices
by increasing sum of the degrees of their neighbours, breaking
ties by original index. This ordering affects only the time
and depth needed for the test.

## 5. Reproduction

Run the [checker](isolated_label.cpp) with assertions enabled.

    g++ -std=c++17 -O3 -march=native isolated_label.cpp -o /tmp/isolated-label
    /tmp/isolated-label

Optional lower and upper arguments select an inclusive
range of keys 10(k−3)+q. The counters before interval tests
are the numbers of pattern lists, assignments of identities,
legal graphs, searches, branches, covers passing §1 and
distinct reordered graphs. The final six counts are first
refutations at depths 1, 4, 12, 34, 64 and any remaining
graphs.

Summing the first part over q gives these totals.

| k | Pattern lists | Identity assignments | Legal | Searches | Branches | Covers | Distinct |
|---|---:|---:|---:|---:|---:|---:|---:|
| 5 | 136,362 | 787,341 | 112,904 | 99,900 | 89,707,094 | 3,334,734 | 770,671 |
| 6 | 87,376 | 183,164 | 68,526 | 40,022 | 6,080,920 | 148,303 | 38,639 |

The interval counts are as follows.

| k | N | Distinct | 1 | 4 | 12 | 34 | 64 | Left |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 22 | 736,098 | 727,086 | 6,719 | 1,721 | 565 | 7 | 0 |
| 5 | 21 | 34,342 | 34,342 | 0 | 0 | 0 | 0 | 0 |
| 5 | 20 | 231 | 231 | 0 | 0 | 0 | 0 | 0 |
| 6 | 21 | 35,837 | 35,057 | 581 | 157 | 42 | 0 | 0 |
| 6 | 20 | 2,770 | 2,765 | 3 | 2 | 0 | 0 | 0 |
| 6 | 19 | 32 | 32 | 0 | 0 | 0 | 0 | 0 |

All other keys have no distinct graphs. The original run
saved the graphs after generation and ran the interval tests
in a second pass in the same order. The program above
combines both passes. Generation took about 66 seconds
of CPU time and intervals about 43 CPU minutes on one core.
All **809,310** tests refuted the candidate graphs.
