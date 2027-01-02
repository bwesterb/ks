# Many choices of the missing basis

Consider an uncolourable family of at most thirty distinct
real rays in dimension three with all perpendicularities and
all T geometric bases. Call a basis *exceptional* if each
of its three rays occurs only in that basis and has degree
three. A basis is *missable* if an independent selection
meets every basis except that one.

**Theorem.** For T ≤ 15 there are at least **16−T distinct
missable bases that are not exceptional**.

For a ray-critical family through T = 14 the theorem of
[107i](107i-two-generating-classes.md) therefore gives
**generating independent selections with at least 16−T
different misses**. Given the graph, each selection generates
all rays by common normals. In particular there are at least
two different such misses for T = 14 and three for T = 13.
For T = 15 this argument supplies the nonexceptional miss
alone. It does not settle generation at fifteen bases.

The proof below combines the weighted bound of
[107zm](107zm-fifteen-bases-off-a-choice.md) with a way of
ruling out whole groups of possible misses at no weight cost.

## 1. Prescribing a direction and protecting bases

Choose any direction u, even externally. Give each basis
omitting u weight one or two. Suppose the total weight on
these bases is at most fifteen. There exists an independent
selection containing u, meeting all bases except one and
**meeting every basis of weight two**.

Indeed discard the slots perpendicular to u and add the
assigned weights of the remaining occurrences at each ray.
The proof of 107zm §2 applies verbatim with repeated bases.
Equivalently, if the total is t then the weighted matrix has
quadratic form t at the unit representative of u. On at most
45 available rays the independent weight is strictly above
13t/15 ≥ t−2. This loses at most one unit. Include u, then
drop it if external. A complete colouring would contradict
uncolourability.

## 2. Exceptional misses and their contacts

An axis a of an exceptional basis F has just one neighbour
p outside F, called its contact. Every selection missing
just F contains p. Otherwise a would complete it. The
three contacts are distinct by uniqueness of the common
normal of any pair of axes. A contact occurs in a basis,
since otherwise replacing p by a would work.

As in [097k](../six-choices/097k-minimum-generators.md),
two exceptional bases F,G cannot have a contact between
them. Such an edge ab, with a in F, b in G, would be the
only one by the square obstruction. Delete both bases,
leaving at most 24 rays. Give the contact of another axis
of F zero by
[093](../forced-one/093-two-wings-at-twenty-four.md).
Restore that axis and b at one. This colours the family.
Nor can F and G have any common contact, since assigning
it zero in the same way would allow restoring the two
corresponding axes.

If a contact p of an exceptional miss occurs just once,
its basis is a **nonexceptional miss**. Indeed exchange p
for a in a selection missing F. The only possible loss
is the basis of p, and it cannot be exceptional by the
preceding paragraph.

When u is perpendicular to any contact of F, a selection
as in §1 cannot miss F. This remains true for external u
since the contact is absent from the selection even after
dropping u.

## 3. Covering enough of the exceptional misses

Write e for the number of exceptional misses and g for the
number of nonexceptional misses. Suppose g ≤ 15−T. Since
each exceptional miss accounts for six distinct rays, its
axes and contacts, and all these sets are disjoint, e ≤ 5.

For a direction u let b be the number of exceptional misses
having a contact perpendicular to u, r the number of bases
through u, and j the number of nonexceptional misses among
those r. It suffices to find u with

    b + r + j ≥ e.

Indeed all exceptional misses containing u already count in
b. Double the weights of the g−j nonexceptional misses off
u and of the e−b exceptional misses left unblocked. The
total weight is

    T−r + g−j + e−b ≤ 15.

Section 1 produces a selection with no possible miss.

**At most two groups of contacts.** Take u perpendicular to
one contact from each group. This gives b = e.

**Three or four groups.** Each group consists of three
contacts. No two in the same group are perpendicular since
a selection contains all three. No contact belongs to an
exceptional basis. Some basis contains at least e−1 contacts.

To see this, suppose every basis contains at most e−2.
Write p for the number of private contacts, those occurring
only once. By §2 each lies in one of the g nonexceptional
misses. Counting all contact occurrences gives

    p ≤ (e−2)g,          6e−p ≤ (e−2)(T−e).

Thus 6e ≤ (e−2)(15−e), false for both e = 3 and e = 4.

For e = 3 choose u to complete two contacts in the basis
just found. Then b ≥ 2 and r ≥ 1. For e = 4 the basis
consists entirely of contacts. Choose any one as u. Again
b ≥ 2, and r+j ≥ 2 whether u is shared or private.

**Five groups.** All thirty rays are now accounted for,
and every basis outside the five exceptional ones consists
of three contacts. Any contact u gives b ≥ 2. If a contact
occurs three or more times, choose it. If a twice-occurring
contact shares a basis with a private contact, choose that
twice-occurring one. In either case r+j ≥ 3.

Otherwise the shared contacts all occur twice, only in bases
on shared contacts. There is at least one shared contact
since T ≥ 12 by
[056x](../base-types/056x-twelve-through-thirty.md).
If there are s shared contacts, their 2s incidences in
these bases give 2s distinct perpendicular pairs. This is
impossible for 1 ≤ s ≤ 15 by
[104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md).
This finishes the proof.

## 4. Controls

The number of possible misses can be large even in known
uncolourable examples. Run `python3 -B good_misses.py`
using the [checker](good_misses.py) and the exact controls
of 107zm.

| Family | T | Selections missing one | Exceptional bases | Distinct possible misses |
|:---|---:|---:|---:|---:|
| Conway–Kochen 31 | 17 | 66 | 0 | 17 |
| Peres 33 | 16 | 200 | 0 | 13 |
| Cubic 39 | 16 | 1,096 | 0 | 16 |

In Conway–Kochen every basis is a possible miss. Having
many choices for the missing basis alone does not force a
KS colouring.
