# Four arbitrary bases after either extreme eight

**Theorem, computer-assisted.** Start with eight real orthonormal
bases in dimension three having 26 distinct contacts across
disjoint bases. Require also all three transverse bases on their
rays. Add any **four** further bases, with arbitrary sharing. A
selection exists meeting every required basis exactly once and
avoiding all perpendicular pairs.

In particular, any uncolourable family lacks an eight with 26
distinct contacts if it has at most **twelve listed bases** or
at most **fifteen geometric bases**. There is no ray bound.

Use the two rigid arrangements of
[056bp29](056bp29-two-extreme-eights.md), called A and B.
The method is the two-charge test of
[056bp25](056bp25-seven-and-four.md). Here even when the
supports determine a further basis only up to the two signs
of a square root we restrict its contacts to every other
basis determined to this accuracy. Testing a product over
the signs avoids solving for the square roots.

## 1. Supports and possible positions

Call the 24 original rays old. Use their integer coordinates
with the diagonal metric G from 056bp29 and the 38 or 36
colourings of [056bp31](056bp31-prescribe-after-eight.md)
hitting all eleven old bases. The support of a ray consists of
the old rays perpendicular to it. Try every support triple
of [056bp24 §1](056bp24-seven-and-three.md) as follows.
A further basis with three old rays is redundant. We can
always pad to four further bases with generic choices.

* A support with two members determines a unique common
  normal p. Take all supports of size at least two by listing
  the normals to old pairs. If another slot of the new basis
  has an old perpendicular q distinct from p, the whole basis
  is determined. Try all such p,q and use the exact positions.
  The three supports in this case are distinct. If a third
  slot has empty support this does not change the calculation.
* If neither other slot has such a q, their supports are both
  empty for p new and both equal to {p} for p old. Record p
  exactly and leave the other two positions unspecified.
* With no multiple support all slots are new. Try zero, one,
  two or three singleton supports. Their targets are distinct
  since two slots with one target identify the third slot as
  old. They are pairwise nonperpendicular by exclusion of a
  square with the two slots. With at most two targets leave
  the positions unspecified. For three use §2.

| Number of old slots | A | B |
|---|---:|---:|
| 0 | 1,896 | 1,978 |
| 1 | 175 | 180 |
| 2 | 17 | 17 |

These counts of support triples include overestimates. Each
available slot at an old colouring has support disjoint from
that colouring.

## 2. Three singleton targets

Write products in G and define u × v here as the ordinary
cross product of Gu and Gv. In physical coordinates this is
a constant times the ordinary cross product of the physical
vectors since G is positive diagonal.

For three singleton targets p,q,r in order let x be the first
slot of the new basis. The second and third slots have
directions x × q and x × (x × q). Indeed x is new. The
condition on the third slot is therefore

    (x·q)(x·r) − (x·x)(q·r) = 0.

Write v = p × q and w = p × v. These form a perpendicular
basis of p⊥. We can write x = sv+w up to scale, since x = v
would violate the equation by q·r nonzero. We obtain

    a s² + b s + c = 0,

    a = −(v·v)(q·r),    b = (w·q)(v·r),
    c = (w·q)(w·r) − (w·w)(q·r).

Reject negative d = b²−4ac. Use

    x = −b v + 2a w ± √d v,

and expand both cross products by bilinearity. Every slot thus
has the form X + Y √d with a choice of sign on the radical.
No division is needed. For a known rational ray set Y and
d to zero. Represent an unspecified position by the zero
vector to allow all products to vanish.

A possible contact between slots in separate bases requires
a vanishing dot product for some signs. Write the product as

    a + b √u + c √v + d √u √v

using the two radicands u,v. The product over both signs
of both roots is

    K² − u L²,       K = a²+u b²−v(c²+u d²),     L = 2(ab−v cd).

Thus a nonzero residue modulo 1,000,000,007 suffices to rule
out the contact, including when a root is rational or the
two roots are dependent. In the [checker](eight_plus_four.cpp)
every input coefficient is reduced modulo that integer P.
The metric dot products have absolute value at most 6P².
The displayed expressions with intermediate reductions use
at most 4P², also within signed 64-bit range.

## 3. Formal choices

For a fixed old colouring, try an available slot in each
new basis. For pairs of disjoint new bases, forbid their
unique perpendicular cell if present. For intersecting pairs
impose no conflict. A solution restores to a genuine colouring
by [056bp24 §2](056bp24-seven-and-three.md), which applies to
four bases. Briefly, among chosen rays orient each remaining
conflict from the ray chosen in the unique basis on that pair,
which is its only origin. A directed triangle would require
different choices at one basis and a square is impossible.
Processing in reverse topological order keeps independent
choices, and every discarded choice has a kept successor in
its only basis.

The only relevant cells have two new slots. If any old slot
in one basis belongs to a support of the other this already
accounts for the only possible contact. Ignore that pair.
For a cell between two new slots, reject it if their supports
have two perpendicular members across them by the square
rule. Apply also the product test of §2. No cell is required
to occur even when permitted.

## 4. Checking four bases

Order support triples with the ones containing old slots first,
then by increasing total availability over all colours, breaking
ties lexicographically. Let B be the first among the four,
allowing ties. If there are m old colours and its total n of
available slots exceeds 5m/2, none of the four has an old
slot. Indeed at most two options can be available in a basis
with an old slot. The four lose fewer than 2m slots in total
against full availability, so some colour loses at most one.
Start at that basis or anywhere if all slots are available.
There remain at least two options each in the other three
bases and at most three cells to forbid, so at least two of
the eight resulting tuples survive.

For each remaining B use an expanded palette of n entries,
one per available choice at each old colour. For each of the
other bases try any support triple ordered at least as high
and any permitted contact to B or no contact. A record gives
the basis and its three masks of available entries with that
contact imposed. If an old slot is available mark all options
available at that entry. We can restore those bases together
by using their selected old slots, compatible with every
originally available choice.

Repeat [056bp25 §3](056bp25-seven-and-four.md). A failed
entry needs an empty domain or two singleton domains, with
just one other possibility. A singleton must reduce both
other domains to singletons which then clash. This uses all
three possible cells, and the two cells at the first basis
use one particular slot there. No other basis can act as
this pivot because each of the others uses different slots
for its two contacts. The same pivot therefore works across
all entries.

Charge twice on empty domains, once on singletons and once
more on a singleton at the specified pivot slot. Two charges
per failed entry are necessary. Group records by the two
masks of entries receiving at least one and two charges.
Use the decreasing total charge and the entry indices of
056bp25 to find triples of groups giving at least two charges
at every entry. Expand these groups back to all their records.
Form the union of live slot tuples over the palette. At most
nine can be covered since each contact cell accounts for
only three. For every small enough union try all permitted
cells among the three bases, including absence. No cover
exists.

## 5. Verification

Run in this directory with assertions enabled.

    python3 -B eight_plus_four.py 0 > /tmp/ks-extreme-a
    python3 -B eight_plus_four.py 1 > /tmp/ks-extreme-b
    g++ -std=c++17 -O3 -march=native eight_plus_four.cpp -o /tmp/ks-four
    /tmp/ks-four < /tmp/ks-extreme-a
    /tmp/ks-four < /tmp/ks-extreme-b

The [generator](eight_plus_four.py) reports 2,088 and 2,175
support triples. The search gives these totals before
deduplicating occurrences of the same three records with
different pivot choices.

| Stage | A | B |
|---|---:|---:|
| First bases after the availability cut | 1,968 | 2,074 |
| Records across all first bases | 7,178,825 | 7,626,738 |
| Record triples passing charges | 25,178 | 3,986 |
| With at most nine live tuples | 102 | 0 |
| Covered by allowed cells | 0 | 0 |

One run of the two searches took 18 and 17 CPU seconds.
