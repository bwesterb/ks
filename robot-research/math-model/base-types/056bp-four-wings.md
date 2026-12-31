# Four wings at a forced one

Consider a finite system of distinct real rays in dimension
three with ten listed orthogonal triples. Impose every
perpendicular pair. Unlisted geometric triples are allowed.

**Theorem, computer-assisted.** If the ten listed bases force
u to one, then u occurs in at most three listed bases.

In particular, suppose the **same nine listed bases** force
two perpendicular rays v,w to zero, possibly after adjoining
them externally. Their common perpendicular u occurs in at
most two of the nine bases. Indeed add u and require the
base (u,v,w), forcing u to one. Neither v nor w occurs
in a listed base by [027c](../zero-arcs/027c-nine-required.md),
so the new base is distinct.

By [056bo](056bo-four-pairs.md) it suffices to exclude exactly
four occurrences. This case has a useful arrangement in the
plane perpendicular to u. The eight mates come in
four perpendicular pairs. In at least two pairs all four
directions of those two axes must be used. Altogether they
determine at least fourteen of eighteen projected directions.

## 1. The four pairs

Any nine listed bases allow u zero by
[057c](../type-costs/057c-one-and-two-terminal-table.md).
Thus all ten bases are necessary and distinct. Assume u
occurs in four, called wings. Each of its eight mates
in the wings occurs once. Indeed each is forced zero, so
[027c](../zero-arcs/027c-nine-required.md) requires at
least nine other bases. Call the six bases outside the
wings outer bases. Let R be their union and N = |R|.

For each mate z let D(z) be its neighbours in R. The eight
sets are disjoint by uniqueness of the common perpendicular.
Each is nonempty, since otherwise we could drop the wing
of z, give u zero and restore z if needed. Let d(z) count
**occurrences** of the members of D(z) in the six outer bases.
There is at most one such occurrence in each base. Try
selecting z with its wing omitted. This is impossible,
so by [056am](056am-two-full-triples.md) at most six of
the nine bases meet z⊥. As the other three wings all do,

    1 ≤ d(z) ≤ 3.

Call slots in D(z) anchored at z. Write A = Σ_z d(z) for
the total anchored occurrences.

Orient the anchored rays towards u. Each projects onto the
axis of the opposite mate in its wing. Indeed any member
of D(z) perpendicular to u would itself be this mate. Call
a wing good if at each of its two mates both directions
along the projection axis are used. Call it bad otherwise.

## 2. At most two bad wings

Choose a mate v as pole, requiring it at one and omitting
its wing. At each other wing, u is the excluded horizontal,
and the blockers of z in that wing are precisely D(z).
They are active at v by disjointness and each is in a
disjoint outer basis. Oriented towards v, their components
along u take both signs if and only if their projections
in §1 use both directions. Thus each remaining bad wing
is exceptional in [056ae](056ae-blockers-on-both-sides.md).
At most two wings are bad, since otherwise we could retain
three.

For each pole v let w be its opposite mate. If two bad wings
remain, two repairs are available in 056ae. The same holds
if, at one remaining wing, the two endpoints have blockers
only on opposite sides of u⊥. This test is read off from the
projected directions in §1. A blocker with all projections
to one directed half-line gives a positive u component when
that half-line has positive inner product with v, and negative
otherwise.

If two wings are bad, **neither can have both endpoints
deficient**. Otherwise choose a pole in a third wing. One of
its two mates puts the blockers of the two deficient endpoints
on opposite sides of u⊥. Indeed their projections, oriented
towards u, lie on perpendicular directed half-lines, so the two
products of coordinates in the candidate pole frame are nonzero
and opposite. Repair both gaps of the first bad wing and one gap
of the other bad wing as in 056ae §3. These three additions cannot
create any simultaneous clash with one another. Within the first
wing the gaps are disjoint, and different wings have no contacts.
Only the costs of collisions with preliminary choices have to
be paid, already covered by the same overlap inequality. Thus
the three-repair bound in 056ae §4 applies. Its requirement of
at least 35 contacts contradicts the upper bound of that note
for four to six pair contexts.

With two repairs the number of contacts m of 056ae is at least
27, 25 or 27 as d(v) is 1, 2 or 3 respectively. The last
uses [056by §2](056by-six-pairs-in-two-planes.md), whose
two-repair inequality applies for any six pairs. Upper bounds
are

    m ≤ A−d(v)−d(w)+15,
    m ≤ N−|D(v)|−|D(w)| + 15−(18−N).                              (1)

The first terms bound contacts at remaining wings. There
are at most fifteen pairs of outer bases, of which at least
18−N intersect, each repeated ray saving at least its
multiplicity minus one.

**Therefore N ≥ 14 and A ≥ 14.** With at least three good
wings this follows at once from 4+4+4+2 distinct anchored
rays. Otherwise use a good wing for the pole. Then (1) gives
25 ≤ 2N−7 and 25 ≤ A−4+15.

## 3. Independent slots

A colouring with u zero is equivalent to independent choices
of one slot per wing pair and per outer triple, forbidding
perpendicular slot choices between **disjoint original bases**.
Different occurrences of a repeated outer ray may be chosen
independently.

Indeed the incidence graph of the eligible slots has no odd
cycle in the sense of [056al](056al-splitting-repeated-slots.md).
The wings are separate components. An odd cycle among the outer
triples would use at least five distinct repeated rays, since
three triples cannot form a cycle with three distinct joining
rays. This contradicts 18−N ≤ 4. The proof of 056al §1 applies
directly with the single ineligible vertex u. Its only use
of eligibility is to ensure the selected rays can be retained
when ties between occurrences are resolved.

Thus a trial is one slot per outer base, respecting that two
slots anchored at opposite mates cannot both be selected. The
wings can then be filled independently. Since u zero is
impossible, every such trial must contain an outer contact,
meaning a perpendicular pair of slots in disjoint outer bases.
At most one contact is available per outer basis pair.

## 4. A finite list of projected directions

Measure azimuth in units of 90° about u. The four distinct
pairs of axes in u⊥ have four distinct residues modulo one.
Order the residues α₀ < α₁ < α₂ < α₃. Encode projected
direction αᵢ+j by the number i+4j modulo sixteen. This
encoding preserves cyclic order and turns of 90°, so strict
comparisons with quarter turns remain exact.

Every outer basis with an anchor has three nonhorizontal
members. Otherwise the anchor and u would have another
common perpendicular beside its assigned mate. Project the
three rays oriented towards u. Each pair of directions
has smaller angular separation strictly greater than 90°.
Two anchors in a base have different groups i. Otherwise
their directions would be opposite and their common
perpendicular the corresponding wing mate. This gives
the possible words for a base. Use 16 as an unspecified
slot in a sorted word of length three. Two specified codes
need different groups and difference strictly between 4
and 12 modulo sixteen. The numbers of words with 3,2,1,0
specified positions are 16,48,16,1.

A fully specified word cannot repeat. Its three directed
unit planar vectors eᵢ determine uniquely the three positive
lengths tᵢ giving (tᵢeᵢ,1) by the equations

    tᵢtⱼ = −1/(eᵢ·eⱼ).

The list of six words can be sorted. Keep one representative
up to a common cyclic shift of codes modulo sixteen and
reflection. These permutations only change the choice of
the first direction and sense of rotation.

In each group i count the four code multiplicities around
the circle. Their cyclic variation, summing only positive
increases, is at most two by
[051l §2](../connectivity/051l-quadrant-switches.md).
Indeed all anchored slots are in untouched bases, and
there are at most six untouched bases. The argument works
unchanged for listed bases. Apply the quadrant assignment
to all geometric neighbours of u including any perpendicular
pairs completed by u in unlisted bases. The only possible
misses are among the untouched listed bases. Opposite
multiplicities sum to d(z) ≤ 3, so each code occurs at most
twice. Three occurrences would force zero opposite and
variation at least three.

## 5. Contacts at every outer slot

For a fixed arrangement of the eighteen slots, take an
inclusion-minimal set F of outer slot contacts that still
prevents an independent choice. Keep all anchor incidences.
We make no assumption that every geometric perpendicularity
between slots lies in F.

**Every outer slot has a contact in F.** For an anchored
slot s at z, take as pole v the mate opposite z. Omit
their wing and the outer basis of s. By 027c select v
on the other eight bases. This gives independent choices
of all the remaining slots, including the three other
wings since u is perpendicular to v. Restore the omitted
wing with v. Now s is free of all anchor conflicts, so
without any contact of F at s we could choose s and have
a formal solution. This contradicts the choice of F.

For an unanchored slot this argument works at every mate v.
In particular its contacts cannot all go to slots anchored
at any one v, since those slots are unavailable when v is
selected.

The two-repair tests in §2 also apply after retaining just F
in the following form. Fix v. Give its wing v, delete the
other wing slots equal to u, and delete outer slots anchored
at v. Every slot choice satisfying all remaining contacts
would extend to a solution. Thus the active problem on the
other nine contexts is still impossible. Apply 056ae with
**slot contacts**, as in [056al §3](056al-splitting-repeated-slots.md).
Even a repeated ray is given one arc at each occurrence,
using the same azimuth sample. A hit at each context without
a simultaneous contact permits arbitrary choices of hit
slots. The repairs use only wing endpoints and all contacts
at these are retained. The bound is therefore unchanged,
counting simultaneous hits separately at each contact. The
contribution of wing endpoints is at most A−d(v)−d(w).
This gives a required number of contacts of F left after
discarding those involving a slot anchored at v.

We use two further consequences at the same stage.

* At an outer basis containing an anchor at v, consider the two
  surviving slots. An anchored one has a blocker at its wing,
  since the two anchors in that basis have different groups.
  An unanchored one has no such blocker. Add to these the
  contacts of F still active at v. If either slot has only one
  blocker, its pair is exceptional. Count these pairs as well
  as the bad wings still present. Three distinct exceptional
  pairs are impossible by 056ae, since even the upper bound
  A−d(v)−d(w)+15 is at most 31. At a wing admitting repairs
  at both slots use the two-repair inequality, without counting
  that wing twice in the test on three distinct pairs.
* For two repairs with d(v) = 3, replace 23 by 27 using
  [056al §4](056al-splitting-repeated-slots.md) exactly as
  in [056bo §2](056bo-four-pairs.md). It suffices that the
  problem on independent slots is impossible. The narrower
  application in 056bo had no repeated slots. We already have
  independence from §3.

Thus use the following lower bounds on the sum of A−d(v)−d(w)
and the number of active contacts of F at v.

| d(v) | One repair | Two repairs |
|---:|---:|---:|
| 1 | 15 | 27 |
| 2 | 13 | 25 |
| 3 | 11 | 27 |

In particular the sum is at most

    A−d(v)−d(w) + 15−ceil(d(v)/2).

Indeed at least ceil(d(v)/2) contacts are needed just to cover
the slots anchored at v, and none of these contacts is active.

### Removing anchors in selected directions

Fix the outer slot contacts F and a pole v. Keep v selected,
so the slots anchored there cannot be used. Choose two or three
directed codes at other wings. Use at most one code per wing
endpoint. If using both endpoints at a wing, choose codes
having opposite signs of their inner products with v.

Temporarily discard all anchor contacts for the chosen codes.
At each corresponding endpoint any remaining blockers project
along the opposite directed half-line. Thus each chosen code
allows one gap repair. The sign condition ensures that two
repairs in one wing are for different gaps. This applies also
if a chosen code was already missing or if an endpoint now
has no contacts. The repairs cannot clash with one another
since different wings have no contacts.

Subtract the number of discarded incidences from the current
contact bound of §5. With three repairs, or two repairs and
a bound now below the appropriate threshold, the modified
slot problem at v **must** have a solution. Indeed otherwise
the same repair estimates as in §5 would contradict that bound.
The calculation can use the arcs on the independent formal
slots even when just some occurrences lose constraints.

Test this on the 3⁶ possible choices of one slot in each outer
basis. Keep the choices that avoid F and all slots anchored
at v. At each other wing the slots chosen must leave one
endpoint available after the discards. If none meets this
test the original contacts F are impossible.

## 6. The test on the six outer bases

The only undefined outer slots use code 16. The following
open intervals give necessary conditions on their positions.
Extend the encoding between successive codes by a strictly
increasing interpolation repeated every quarter turn.
Comparisons with 90°, 180° and 270° stay exact.

* If the two known codes are a,b in the cyclic order with
  4 < b−a < 8, the remaining direction belongs to
  (b+4,a+12) modulo sixteen.
* With only code a known label the other two slots in their
  cyclic order. They lie in (a+4,a+8) and (a+8,a+12).
* With no code known place no angular restriction. Some such
  rows may use a ray perpendicular to u.

An optional contact must allow angular difference strictly
between 4 and 12 modulo sixteen. All four-cycles are
excluded unless some opposite pair might represent the
same underlying ray. In particular two formal outer slots
can coincide only in different rows, with compatible angular
positions, and either both unanchored or both anchored. The
two rows joined by the tested contact must be disjoint,
excluding coincidences between slots of these rows.

Use the projected sign identity of
[056ap](056ap-signs-without-azimuth-order.md). For an active
path i,a,b,j of three perpendicular steps, write [s,t] for
the sign of u·(s×t). Then

    sign(i·j) = [i,b] [a,j].

Whenever the angular intervals give definite nonzero signs
on the right, and negative dot product is impossible on
the left since the projections are at most 90° apart,
require a positive product. Test all paths formed by adding
one possible contact. A row without angular information
cannot contribute a definite sign.

Each trial in §3 gives a list of possible contacts. To hit
every such list, branch on a shortest unhit list, excluding
each earlier choice from later branches on that list. Include
the incidence requirements of §5 among the lists used for
branching. A chosen contact must still be the sole hit of
some trial, by minimality. Reject when the number of untouched
slots exceeds twice the remaining allowance of contacts.
Discard candidates failing the upper bounds on available
contacts at each v. At completion apply the repair tests and
[squared_intervals.hpp](../squared_intervals.hpp), whose
necessary conditions allow coincident formal vertices.

## 7. Reproduction

Run the [checker](four_wings.cpp) here with assertions enabled.

    g++ -std=c++17 -O3 -march=native four_wings.cpp -o /tmp/four_wings
    /tmp/four_wings

The first count is the number of sorted lists of six words
after the upper multiplicity bounds and exclusion of repeated
full words. The second keeps admissible lists up to rotation
and reflection, including the contact bound at the end of §5.
The third keeps lists with possible contacts and a nonempty
choice of contacts at every trial and required incidence.
Then follow search nodes and depth-one interval tests.

| Anchors | Lists | Representatives | Searched | Nodes | Tests |
|---:|---:|---:|---:|---:|---:|
| 14 | 15,151,432 | 0 | 0 | 0 | 0 |
| 15 | 4,120,336 | 1,084 | 724 | 3,308,187 | 4,005 |
| 16 | 689,880 | 500 | 343 | 4,387,348 | 10,691 |
| 17 | 65,360 | 121 | 102 | 1,303,520 | 429 |
| 18 | 2,768 | 17 | 16 | 113,488 | 0 |

All 15,125 tests give contradictions. Thus four wings
are impossible.
