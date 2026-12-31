# A forbidden pole allows only four occurrences through any two labels

In real dimension three impose nine listed bases and every
perpendicular pair. Additional geometric triples may go unlisted.
Let X be a ray, possibly external. Call a ray horizontal if
perpendicular to X. Count its occurrences in the nine bases.

**Theorem, computer-assisted.** If X cannot be selected,
then any two distinct horizontal rays have **at most four**
occurrences between them.

Consequently, a horizontal of multiplicity three precludes
**any other repeated horizontal**. For six horizontal
occurrences through three rays the only possible distribution
is 2+2+2. Also, if ten listed bases force u to one and u
occurs three times, then every neighbour of a mate of u
apart from u itself occurs at most twice. Indeed omit the
mate's basis and prescribe the mate, which is impossible
on the remaining nine. There u has two occurrences, so
any other horizontal has at most two. The other mate in
the omitted basis has just one occurrence overall, since
it too is forced zero and needs nine bases outside itself
by [027c](../zero-arcs/027c-nine-required.md).

## 1. Reduction to 3+2+1

Use 027c again. All nine bases are distinct, X is absent
and each basis has at most one horizontal. The number k
of horizontal occurrences is at most six by
[056am](056am-two-full-triples.md). Each horizontal occurs
at most three times by [056bo](056bo-four-pairs.md).
Suppose two horizontals A,B have at least five occurrences
in total. They have precisely five by
[056by](056by-six-pairs-in-two-planes.md). They can receive
zero together by [056by4](056by4-five-pairs-on-two-labels.md).
Thus there must also be a horizontal C in some basis,
or we could select X. This leaves 3+2+1, in order A,B,C.

There are six binary pairs and three full bases once
we prescribe X and remove A,B,C. Of the 21 active slots
at least 17 are distinct. To see this, complete all
geometric bases on the active rays together with the three
horizontal labels, still setting these labels zero. Take
a smallest contradictory subset of active rays, keeping
all these conditions internal to the subset. As in
[053b §1](../plane-types/053b-five-coplanar-rays.md),
[028b](../active-audit/028b-context-search-and-rigidity.md)
and [030](../active-extension/030-seventeen-nonorthogonal.md)
give size at least 15, with four distinct horizontal
completions necessary at size 15 and five at size 16.
Neither is available. This use of the small classifications
does not require irredundancy of the three labels.

At most four slots repeat, so an incidence cycle has
at most four contexts. A cycle on three contexts
would put three bases on the same triangle. We may
therefore split repeated slots by
[056al §1](056al-splitting-repeated-slots.md). Keep
an inclusion-minimal set of contacts between active
slots of disjoint original bases, still preventing
a selection. Each active slot needs a contact by 027c.
Write m for the number of retained slot contacts.

## 2. A fourth row with a fixed zero

Use the five pairs through A,B and the four remaining
bases as rows, with all terminology and checks of 056by4.
The occurrence of C in one row must be given zero. It
has no hit, since a leaf of the first five pairs can
have no horizontal neighbour other than its own label.

Here A,B might be perpendicular. For this case use
the same tests of 056by4 §2 starting with p = 0.
There is no cross contact. Each double hit gives strict
sign conditions, and each two-hit slope test is likewise
a finite collection of strict inequalities witnessed by
the actual third slope. They all persist for sufficiently
small positive p with the same leaf slopes, sides and
witnesses. Thus the same 123 orders cover this case too.
This perturbation only concerns the tests of §2. The
subsequent geometric restrictions still use the original
hypothetical configuration.

Run the side tests on the first five pairs alone.
At most two can be exceptional, since three would
require m ≥ 35 whereas m ≤ 33 at k = 6 by
[056ae §1](056ae-blockers-on-both-sides.md). With
two repairs the threshold strengthens to **m ≥ 27**
as in 056by §2. Both bounds apply to retained slot
contacts by the same argument as 056al §§3–4. In
particular, the two repairs may be on distinct gaps
of one pair. Thus either a common side is present at
both leaves of one of the first five pairs and all
four others are good, or at least 27 contacts are needed.
In the latter alternative require the number of cross
contacts and hits together to be at least 21, since at
most six contacts can join the four rows.

For each eligible four-row choice, try each row whose
hit pattern has an empty slot. Designate such a slot C,
using just the first empty slot since they are still
interchangeable within that row. In the initial check
on four bases and in all tests of extensions remove
that slot from the choices. In particular every witness
must avoid it, and every new contact must cut a live
tuple avoiding C. The preliminary witness tests before
designation remain necessary by relaxation.

Add the perpendicularity of C to X. The other two slots
in its row are active even without hits and both obey
the bounds on K in 056by4 §4. Here K for either one is
its retained contact degree, since C occurs once. The
proof of the common-neighbour bound is unchanged. For
the final square check exclude identifications involving
C and exclude identifications of any two of the twelve
binary leaves. Allow up to four identifications.

## 3. Reproduction

Run in this directory with assertions enabled.

    g++ -std=c++17 -O3 -march=native six_pair_labels.cpp -o /tmp/six-pair-labels
    /tmp/six-pair-labels

The [driver](six_pair_labels.cpp) selects the six-pair
version of the [056by4 search](five_pair_slots.hpp).
Output columns are as in 056by4 §5, adding depths
8 and 16 before the survivors. The four-row trials
precede the designation of C. The following column
counts trials **with** a designation passing the
four-base test, so may be larger.

| Cross contacts | Keys | Trials | After four bases | Nodes | Covers | Depth 1 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 28 | 2,149 | 255 | 342 | 46 | 46 |
| 1 | 50 | 26,482 | 10,289 | 17,283 | 879 | 868 |
| 2 | 36 | 192,957 | 176,725 | 340,254 | 12,820 | 12,314 |
| 3 | 8 | 244,780 | 351,842 | 809,010 | 27,073 | 25,865 |
| 4 | 1 | 97,671 | 201,320 | 519,320 | 10,916 | 10,474 |

Among 49,567 initial interval tests the counts reaching
depths 2, 4, 8, 16 are respectively 34, 15, 11, 10. All
are refuted.
