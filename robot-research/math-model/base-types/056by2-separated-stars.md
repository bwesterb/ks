# Five occurrences on two separated stars

Let R be the union of nine listed bases of real rays in dimension
three. Impose all perpendicular pairs. Additional unlisted
bases are allowed. Fix two
distinct rays A,B in R. Call the other slots in listed bases through
A the leaves at A, and similarly for B.

**Theorem, computer-assisted.** Suppose A,B have total multiplicity
at least five, with no perpendicular pair between their leaf sets.
Then A and B can be given zero simultaneously.

In particular this holds for **any two perpendicular rays** with
at least five occurrences between them. Indeed if their common
perpendicular occurs in R, select it on the remaining eight
bases by [027c](../zero-arcs/027c-nine-required.md). Otherwise
each leaf has nonzero component along their common perpendicular,
so leaves at opposite centres have nonzero dot product.

The proof below reduces a hypothetical obstruction at any order
to **24 rays**, with all 22 slots besides the five occurrences
of A,B distinct. Four full bases have projected directions linked
by quarter turns. There are two cases depending on which centre
has a full complement of blockers.

## 1. Four full bases

Assume A,B cannot both receive zero. Their common perpendicular
x is absent by 027c, and it cannot be selected as an external
ray. By [056by](056by-six-pairs-in-two-planes.md) A,B together
have exactly five occurrences, with three at A and two at B
after relabelling. The leaves at A and B are disjoint, since
a shared leaf would be x.

Put A,B at zero. Their five bases then supply five binary
pairs, and the other four bases are called full. Retain all
other variables, including any additional ray perpendicular
to x. Use the contacts of [056bj §2](056bj-nine-base-cost.md).
Every occurrence of a variable needs a perpendicular neighbour
in a disjoint basis. In a binary pair, such neighbours give
blockers of the corresponding endpoint.

Call a pair good if at each endpoint the blockers, oriented
towards x, occur on both sides of the plane of the pair.
If two pairs fail this condition, the two-repair inequality of
[056ae](056ae-blockers-on-both-sides.md) requires at least
25 distinct contacts. This application with a possible extra
variable of height zero is justified exactly as in 056bj §2.
Blockers at pair endpoints have strictly positive height since
their only possible horizontal blocker is the excluded centre.

There are at most 5·4 + 6 = 26 potential witnesses, each a
pair of bases with one of them full. Pair-to-pair contacts
are excluded by hypothesis. Distinct bases share at most
one ray and if they do, they cannot witness a contact.
Let q be the repetition excess of the 22 variable slots.
For q ≥ 2 at least two of the 26 positions are intersections,
leaving at most 24 contacts. At q = 1 the unique repeated
variable needs a blocker. An edge to a mate cannot give this,
as the mate's only base contains the repeated variable. Thus
an extra pair occurs at that variable. Its two occurrences
cost two disjoint base pairs for one contact. Indeed an
intersection between an occurrence and the blocker's base
would repeat a second variable, or else share A or B. Two
different pairs in the same plane admit no perpendicularity
between their endpoints. Again at most 24 contacts remain.

## 2. Projecting the rows

At a centre Z, either A or B, say a slot in a full base
hits a binary endpoint when it is a blocker there. A blocker
cannot lie in Z⊥ since then it would be the mate in the pair.
Orient the blocker towards Z and project onto Z⊥. Its
direction is along that mate. If the binary pair is good,
the four directions of its two axes are all needed, as in
056by §3. Every full base can supply at most one hit to
that pair. Thus it supplies exactly one, each of the four
directions used once.

A full slot cannot hit two different endpoints at the same
centre, by uniqueness of the common perpendicular with Z.
If a full base supplies any hit at Z then none of its slots
is perpendicular to Z. Indeed a perpendicular slot would be
the endpoint just hit, contradicting disjointness. Thus the
three projections of that base, oriented towards Z, have
pairwise smaller angular gaps strictly greater than 90°,
by subtracting their positive Z components.

**Three hits at A.** Call a full base complete at A if it
supplies a hit to each of the three pairs there. With 90° as
angular unit and the three pairs in order of their residues,
the three directions are

    α₀+j,   α₁+j+1,   α₂+j+2,       0 ≤ α₀ < α₁ < α₂ < 1

for j modulo four. Indeed they occupy three consecutive
quadrants with strictly increasing residues. The directions
determine the full base uniquely, since after scaling to
unit A coordinate all three pairwise products of projected
lengths are fixed by perpendicularity. Thus possible complete
bases are quarter turns of one another about A. They are
disjoint since no directed projected slot repeats.

## 3. At most one deficient pair unless A is complete

Suppose two or more pairs are deficient. Then q = 0 and
at least 25 of the 26 possible contacts are required. Each
incomplete full base loses at least one potential witness
at A. If all four are complete, all three pairs at A are
good, since all four rotations are present. There are also
at least seven hits at B.

We rule out the remaining case of three complete bases.
Number these as consecutive quarter rotations T₀,T₁,T₂.
Every pair of them must have a contact and each must also
contact the incomplete base, since its one missing hit at A
already consumes all slack.

Among the three consecutive angular gaps of T₀ each lies
strictly between 1 and 2, and the sum is 4. A contact across
one quarter turn requires a gap equal to 3/2. Indeed the
original two slots have zero dot product. Their projected
dot product must therefore be unchanged by the turn, requiring
equal cosines before and after. The reverse order cannot
work. Using the same slot in both rows cannot work either.
At most one gap can be 3/2. Across a half turn, slots of
different residues have dot product twice the product of their
A components, nonzero.

Take unit representatives e₀,e₁,e₂ of T₀ directed towards A.
Number them cyclically so the contact is e₀ perpendicular to
the positive quarter turn of e₁. In these coordinates write
A = (a,b,c) with a,b,c positive. The rotation
R v = (A·v) A + A × v has the required sign, since
(e₀ × e₁)·A = c > 0. Thus

    ab − c = 0.

A contact of a slot with its half turn forces one of
a²,b²,c² to equal 1/2. Since c² = a²b², only a² or b²
can do so. Hence

    6(a²,b²,c²) = (3,2,1) or (2,3,1).

Use coordinates on the basis a e₀,b e₁,c e₂, making A equal
to (1,1,1). With d the displayed integer triple, six times
the Euclidean dot product is the diagonal product with d.
Six times the cross product has coordinates

    (6/dᵢ) (uᵢ₊₁ vᵢ₊₂ − uᵢ₊₂ vᵢ₊₁)

with indices cyclic, using c = ab. The rotations, the six
leaves normal to A and a slot in T₀ or T₁, and all subsequent
common perpendiculars thus use only integer operations.

In the incomplete base let u and v hit leaves e and f of
distinct pairs. Its other slot w hits none. If u or v is
perpendicular to a slot in one of T₀,T₁,T₂, name it u.
Taking common perpendiculars determines u, then v, then w.
Otherwise w must contact both T₀ and T₁, determining w,
then u, then v. No input pair for these operations coincides,
since q = 0 and no full slot is A. Trying the 864 possibilities

    2 metrics × 6·4 ordered leaf pairs × (9 + 3·3)

gives no such row. The function `three_complete` in
[the driver](separated.py) checks this.

## 4. Two good pairs at both centres

Assume now that A is missing at least one complete row.
At most one pair is deficient. In particular both pairs
at B are good, since otherwise all three at A would be good.
No full base can meet any pair. Such an intersection costs
all hits from that full base to pairs at the same centre,
by uniqueness of the common perpendicular with the centre.
At A even one deficient pair leaves at least 4+4+2 = 10
required hits and the other three full bases allow only
nine. At B if the two pairs are good we need eight hits and
the other three full bases allow only six. In the other
case of four complete rows at A, every full slot already
hits a leaf at A, so cannot itself be a B leaf by
hypothesis or an A leaf by §2.

**Two good pairs at one centre.** These supply two hits in
every full base. In angular units as above, put the directions
of the first pair at j = 0,1,2,3. Write the second pair's
directions as β + l with 0 < β < 1. The two directions joined
in any row satisfy l−j = 1 or 2 modulo four. The offset
is constant. Otherwise an offset 2 is followed cyclically
by an offset 1, using the same second direction twice. By
reversing orientation if necessary and choosing the angular
origin, write the directions in row j as

    j,      j+δ,      j+εⱼ,      1 < δ < 2,    δ+1 < εⱼ < 3.        (1)

The last interval follows from the required gaps of the
triangle. Thus the four third directions lie in disjoint
intervals. A third slot cannot repeat a slot hitting either
good pair, since its repeat would give a second hit at that
pair in its row. Hence all four full bases are disjoint.
There are two good pairs at A, proving the claimed order 24.

## 5. A finite check on four rows

The four full bases are the rows, with slots numbered 0,1,2
within each. A choice of one slot in each row can be completed
at A,B if it does not hit both endpoints of any binary pair
and the four slots are independent. Indeed the remaining binary
choices at different pairs have no conflicts.

**All three pairs at A good.** Order the rows by the quarter
rotations at A, with slots as in the three-hit description.
In row j slot i hits pair i at A, at endpoint of parity j
after naming the two endpoints. At B designate a pair
with four hits and place its hit in each row. Give the
other pair at most one hit per row. Require both endpoints
to occur in each pair. The designated pair hits its endpoints
twice each if the other pair receives fewer than three hits.
Indeed then §3 implies at most one deficient pair, which
must be the latter one. In both pairs name the first used
endpoint zero. Skip when two slots share both an A and
a B endpoint.

No such assignment of hits alone blocks all 81 choices.
By §3 every possible contact belongs to one of two orbits,
each of which is either absent or present in full.

* For some i modulo three a contact from (j,i) to
  (j+1,i+1) for every j modulo four, by the gap of 3/2.
* For some l modulo three a contact from (j,l) to (j+2,l)
  for j = 0,1. Here only one slot can have squared A
  component 1/2, since the components are nonzero and
  their squares sum to one.

Try each orbit choice. Check all selections again including
these contacts. Test surviving graphs by squared-cosine
intervals.

**One pair at A deficient.** Use (1) at both centres. At B
let the two hits be slots 0 and 1, each hitting the endpoint
of parity j of its B pair. At A use any permutation of the
four rows with the first row fixed, and in each row any
permutation of the three slot positions in (1). For each of
the two good pairs at A the endpoint alternates with A-row
parity. This applies also to the third A pair wherever it
has a hit. Indeed its four possible directions differ by
quarter turns, and the interval for εⱼ in (1) has length
less than one. Try the proper masks of occupied rows for this
pair using both parities. If it hits all four rows it is
good, since all four directions occur exactly once.

Between consecutive rows of (1) a contact can go from slot i
to i+1 modulo three, or from slot 2 to slot 2. This follows
by subtracting the directions in (1) and requiring a difference
strictly between 1 and 3 modulo four. At opposite rows only
slots of equal index can be joined. Slots of different indices
are too close.
Require the possibilities at both centres.

For every remaining choice of four slots record the possible
contacts that could block it. Branch on a shortest nonempty
list, excluding earlier alternatives from later branches.
An empty list rules out the branch. All inserted contacts,
including the initial hits at the leaves, must avoid squares.
At completion use the interval test again.

## 6. Reproduction

Run `python3 -B separated.py` from this folder. The
[driver](separated.py) enumerates the two cases. Each output
graph includes x as a formal common perpendicular to A,B.
The [checker](separated.cpp) uses
[squared-cosine intervals](../squared_intervals.hpp) at
depth one. At build time the driver adds one rule to a
temporary copy of the header. Slots of complete rows hitting
the same A pair have equal squared A components by §2.
Intersect their intervals at each contraction pass.

The table counts labelled assignments after the
initial repeated-hit checks, then tests and unresolved tests.

| Good pairs at A | Assignments | Interval tests | Unresolved |
|---:|---:|---:|---:|
| 3 | 75,348 | 5,118 | 0 |
| 2 | 48,512 | 18,954 | 0 |
