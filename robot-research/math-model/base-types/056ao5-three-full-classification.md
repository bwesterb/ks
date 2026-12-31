# Classification with three full triples and six active pairs

**Theorem, computer-assisted.** Prescribe a real ray x at one in
dimension three. Require at most one selection on each perpendicular
pair and exactly one in each of at most **nine** listed orthogonal
triples. Assume at most three listed triples consist entirely of
active rays, meaning distinct from x and nonorthogonal to it.

The prescription fails if and only if the list has three full
triples and six binary ones and, after relabelling, the contacts
between disjoint triples contain one of the ordinary and merged
patterns of [056ao3](056ao3-two-contact-patterns.md). Use the
unbarred binary option for the one with squared cosine at most
\(1/2\) with x, breaking ties as needed. Sufficiency follows
from 056ao3. Below we prove necessity.

Counting the distinct rays in the listed triples together with x,
the possible sizes of such an obstruction are **26, 27 and 28**.
All occur, by 056ao3. With 26 there are precisely the two quintic
placements of [056ao2](056ao2-quintic-poles.md). Neither can occur
in an uncolourable family of at most 31 rays by
[056ao4](056ao4-no-small-completion.md).

**Consequence.** On at most 24 covered rays with nine distinct
listed triples, a prescribed external one is always possible if
at least six triples meet its perpendicular plane. At 25 covered
rays failure in this case cannot occur inside a KS system of at
most 31 rays containing the prescribed ray too.

For example, suppose ten geometric bases on 25 covered rays
force a ray u to one. By
[056bp12](056bp12-one-repair-per-mate.md), u belongs to two
bases, the wings, and its four mates are private. Omit the
wing of a mate v. The other nine bases cover 23 rays and
cannot permit v at one. One of them meets the perpendicular
plane of v at u. Thus among the eight bases missing u,
**at most four** contain a neighbour of v. This improves the
upper bound five of [056bp6](056bp6-two-wing-budgets.md)
at order 25.

The proof uses the hand reduction of
[056an](056an-the-odd-incidence-cycle.md), then the search of
[056am](056am-two-full-triples.md) with three changes. We use 27
cells instead of nine, allow two deficient pairs when the contact
count reaches 27, and break fewer symmetries.

## 1. Slot contacts

By 056am and [027c](../zero-arcs/027c-nine-required.md)
a failed prescription requires nine distinct triples missing x,
three full and six binary after removing horizontal rays. By
056an the eligible incidences have no simple cycle with an odd
number of contexts. Hence
[056al](056al-splitting-repeated-slots.md) permits working with
**slots**. Even with repeated rays split into independent slots,
one cannot choose a slot per context avoiding simultaneous
choices of perpendicular slots in disjoint original triples.

Retain an inclusion-minimal list of slot contacts preventing such
choices. Write m for its size. Call a binary context deficient
when some slot there meets at most one retained contact. Every
slot of every context needs at least one, since 027c allows x at
one on the other eight triples and an isolated slot can be
restored.

**At most two** binary contexts are deficient. Indeed we have
m ≤ 33 by [056ae §1](056ae-blockers-on-both-sides.md). For three
deficiencies the angular estimate of 056ae §4 with b = 6, f = 3
requires m ≥ 35. This estimate carries over verbatim to slots,
as in 056al §4. When a preliminary selection uses every context
and contains no retained contact one may pick an arbitrary used
slot in each. A repair at any deficient slot uses the gap free
of blockers from retained contacts, adding that slot only in
its own context.

With **two** deficiencies use instead the constants L,B,P,C,E
of 056al §§3–4. Repair one gap at each deficient context. The
calculation there now gives

    3L + 5B − 7P ≤ m C + E/2,       m ≥ 27.

Indeed twice the surplus at m = 26 is 16,147,342. Again the
number of contact pairs between the two repaired contexts is at
most one, as required in the payment for nonmonotone widths.

## 2. Arrow graphs

Follow 056am §§1–3. The nine full slots are roots 0,…,8. The six
long options are 9,…,14 with short partners 15,…,20. Each
retained contact at a short option gives a projection arrow
from its other end to the long partner. All other retained
contacts are terminal. Each cell now chooses one root per full
context in a 3 × 3 × 3 array. Mark the roots chosen and propagate
along arrows. At least one terminal contact must have both its
ends reached in each cell. This is equivalent to failure of all
formal choices, as in 056am.

Use M(v) for the set of cells reaching v. Store it also by its
set of root indices whose slices form this union of cells. If
the union fills the array, normalise the index set to all nine
roots. Otherwise it is unique since the complement is a product
of three nonempty sets. The mask order is first cardinality of
M and then integer value of the nine-bit index set.

Along arrows M can only increase. Each incoming arrow needs a
cell reaching its source but no other input at that target,
by minimality. Thus equality on an arrow forces a single input.
Place targets with a single input last among ties of M, keeping
their topological order, and sort the others in the tie by
integer value of predecessor set as in 056am. The latter have
all inputs strictly earlier in mask order. Two targets with
single inputs are now allowed by §1.

Use all 1,296 permutations of roots preserving the partition
into full contexts. A sequence of M in least sorted order under
these permutations has its next mask least under the subgroup
fixing all preceding masks individually. Otherwise an image can
keep the preceding entries and supply a smaller next one, and
sorting can only improve this image. This necessary condition is
the only symmetry test during the enumeration.

## 3. Cover and sign tests

As in 056am, forbid contacts between contexts already linked,
reject impossible squares even with potential identifications
of slots, and compare the common neighbours of any two short
options during enumeration of inputs. At a complete list of
arrows use the same test for essential arrows. For each cell it
computes the single-arrow deletions which would disable every
terminal contact chosen so far that covers that cell. If an
arrow can no longer be essential, reject.

There are at most 18+15 incoming arrows as each target uses
at most one input from each full context, plus earlier long
options. Terminal candidate pairs number at most

    3·9 + 9·6 + 15 = 96,

so unsigned 128-bit masks suffice. Branch on a missed cell or
an unsatisfied contact-degree requirement, preferring small sets
of options. A terminal contact may be added only if it hits a
new cell and does not deprive any earlier one of its last
private cell. As usual forbid previous alternatives on later
branches. Thus if m₀ contacts are already specified including
all the arrows and k cells are covered, then

    m ≤ m₀ + 27−k.

When m₀ < k only one deficiency is possible by §1. Check
available endpoints as in 056am §4. In the summed demand
bound one long slot may save one contact per still-available
deficiency in addition to those used by short slots with one
contact.

On each resulting graph apply
[056ap](056ap-signs-without-azimuth-order.md). Use one formal
direction per root and per long option. All three-edge signs use
the same guarantee of distinctness as the square tests of 056am.
If two binary contexts are deficient the checker skips this stage.

For m ≤ 26 and one deficiency the two-gap estimate of §1
requires blockers on **both sides** at every other binary slot.
At slots with two blockers this gives a cyclic sign constraint
as in 056ap §2. If both slots of the deficient context have
just one blocker, those two blockers must lie on the same side.
Otherwise we can repair both gaps in that context, contradicting
the same estimate. The checker uses at most six passes of sign
propagation. It rejects only on an explicit contradiction.

## 4. Geometry and reproduction

Use the interval test of 056am §5, still with 28 formal labels.
A trial splits a widest height among long options after at most
18 passes per box. If needed, repeat the 056am version including
root heights as possible splits and up to 32 passes. As there,
all arithmetic is integer and outward, each split covers the
original box, and stopping without a contradiction is always
inconclusive.

A third pass, only for graphs surviving both earlier tests,
uses the real Gram relation in a plane. Take two active
neighbours j,z of i and let the squared lengths and cosines be

    h = 1−c(i),     a = c(j)/h,     b = c(z)/h,     w = (j·z)²,

where c is the squared overlap with x. After normalising the
projection of x onto i⊥, the three rays there have pairwise
squared inner products a,b,w. Thus w is one of

    (√(ab) ± √((1−a)(1−b)))²,

and the relation is symmetric in a,b,w. Coincident rays do not
affect it. For the minus sign the expression inside the square
increases in each argument, so endpoint bounds followed by
squaring suffice. For the plus sign replace b by 1−b in the
minus case and complement the result. Take the interval hull
of the surviving intersections. Use the same relation for a
and b in turn, then contract c(j),c(z) from ha,hb.

The checker omits some redundant neighbour pairs and applies
this test on alternate passes of the second loop. It computes
integer square roots by correcting an initial estimate in both
directions until the exact floor conditions hold. Hence even
the additional tests require no floating-point accuracy.

Run in this directory with assertions enabled and a compiler
supporting unsigned 128-bit integers.

    g++ -std=c++20 -O3 -march=native three_full.cpp -o /tmp/ks-three-full
    /tmp/ks-three-full > /tmp/three-full.out
    python3 -B three_full_aliases.py /tmp/three-full.out

The [checker](three_full.cpp) visits these numbers of arrow
prefixes including the empty one.

    1, 3, 36, 867, 34084, 1774052, 106187337.

The terminal searches visit **10,368,901,389** nodes. The counts
include repeated labellings.

| Deficient pairs | Graphs tested |
|---:|---:|
| 0 | 3,939,597 |
| 1 | 85,215,274 |
| 2 | 0 |

The sign test leaves **9,441,735** interval inputs. There are
**420** second passes and **215** third passes, with
**534,356,235** interval boxes across all three passes.

Of the **10** unresolved labelled inputs the
[identification check](three_full_aliases.py) exhibits a permutation
taking **5** to the ordinary pattern and **5** to
the merged pattern. It respects the division into triples and the
long and short positions. Thus in any real obstruction some
inclusion-minimal contact list has one of the two claimed forms.
The permutation test allows further geometric contacts.


The original run separated the third pass from the first two.
There were 529,170,676 boxes before the third pass. Replaying all
215 remaining rows with the published checker's `--gram` option
gave 5,185,559 further boxes and exactly the same ten inputs
to the identification step.
