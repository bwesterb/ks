# Three more bases after the four transverse triples

Take the seven pairwise disjoint real orthonormal bases
with all 21 contacts from
[056bp23](056bp23-seven-with-all-contacts.md). Call their
21 rays old. Require the seven bases and all four transverse
triples on these rays. As always require at most one selection
on each perpendicular pair.

**Theorem, computer-assisted.** Add any three further
required bases, with arbitrary sharing. There are still at
least **four colourings**. In fact at least four distinct
colourings of the old rays extend.

Consequently any uncolourable family of at most **fourteen
geometric bases** lacks a complete seven on pairwise disjoint
bases. There is no ray bound. Uncovered rays can be set to
zero. An independent consequence is that any prescribed
pole at one, even external, leaves at least four choices on
the eleven old bases alone.

## 1. Old colourings and new bases

The seven bases have 51 colourings obeying all perpendicular
pairs. Of these, 24 also hit every transverse triple. Work
with this latter palette.

The support of a ray is the set of old rays perpendicular
to it. Use the 96 supports of size at least two from
056bp23, together with the empty set and all singletons.
Each ray is available in at least four palette colours,
meaning no member of its support is selected. This verifies
the prescribed-pole assertion. Availability of an old ray
means it has already been selected.

For a new basis consider its three supports as an unordered
triple. The following list may include unrealizable cases.

* If a ray p of the new basis has support of size at least
  two, then p is one of the known normals. If a second slot
  has an old perpendicular q distinct from p, use the common
  normal of p and q for that slot and complete the basis. If
  there is no such q at either remaining slot, both their
  supports are empty for p new and both equal {p} for p old.
* Otherwise list up to three singleton supports with the
  remaining slots empty. The singleton targets are distinct.
  Two equal targets would identify the third slot as old,
  giving it at least two old perpendiculars. Also distinct
  targets must be pairwise nonperpendicular, since otherwise
  the two slots and corresponding targets would form a
  square. An identification would again put an old ray
  in this basis.

There are 1,877 triples after deduplication.

## 2. A small problem for each colour

Fix a palette colour. At each new basis take the available
slots as its domain. Between disjoint new bases forbid their
one contact if present. Impose no other conflicts.

### Restoring choices between intersecting bases

A solution gives a colouring. This argument works for up to
four new bases. For each of the distinct chosen rays, call
the new bases that chose it its origins.

Let x,y be perpendicular chosen rays. Neither was already
selected on the old bases. Every origin of x must intersect
every origin of y, since choices at disjoint new bases obey
their contact. Any common ray other than x or y would
force the two origins to be the same basis on x,y and that
ray. Thus one of the two origins is the unique basis on
x,y. Suppose it chose x. Then it is the **only** origin
of x. A second origin paired with an origin of y could
no longer have either member of the pair equal to that
unique basis.

Direct the conflict from x to y in this case, and from y
to x in the symmetric case. A directed triangle would
require the one basis on the three mutually perpendicular
rays to have made three different choices. A four-cycle
is impossible geometrically. Hence this directed graph
is acyclic.

Process the rays in reverse topological order, keeping a ray
if none of its successors was kept. The kept rays are
independent. If x is discarded, it has a kept successor y,
and its only origin contains y. Thus all new bases are
hit. The old selections stay compatible by availability.

### When a colour can fail

If an old ray is the only available slot of a basis, that
choice cannot clash with any available ray. Ignore such
a resolved basis. For each new basis i use subsets of the
24 colours,

* Dᵢ where its domain is empty,
* Uᵢ where its domain is a singleton **other than an old ray**,
* Sᵢₐ contained in Uᵢ where that singleton is slot a.

If no domain is empty and no unresolved singleton occurs,
there is a solution. Keep two options at each unresolved
basis. With three bases, each contact removes at most two
of the eight tuples, and there are at most three contacts.
Fewer bases are immediate.

With just one unresolved singleton, its selection leaves at
least one option at each other basis. For failure both must
be left with just one and those survivors must conflict.
Thus the three contacts use the singleton slot twice in
its basis and **different slots** in each of the other
two bases. This identifies a unique possible basis i and
slot a independently of the colour, determined entirely by
the contacts between the new bases. If the required pattern
is absent, no failure with just one unresolved singleton
is possible.

## 3. Counting

Charge each basis the price

    cᵢ = 2|Dᵢ| + |Uᵢ|.

Every failed colour costs at least two across the three
bases, except possibly in Sᵢₐ for the identified slot.
The checker finds cᵢ ≤ 13, with cᵢ + |Sᵢₐ| ≤ 24.
To bound the number of failed colours by twenty we need
a little more than the total-price argument. For a fixed
candidate slot the set of possible failures is contained in

    D₁ ∪ D₂ ∪ D₃ ∪ Sᵢₐ ∪ (U₁∩U₂) ∪ (U₁∩U₃) ∪ (U₂∩U₃).

[seven_plus_three.py](seven_plus_three.py) computes these
sets using bit masks. To test a putative 21 failures it
suffices to have cᵢ + |Sᵢₐ| ≥ 16 and each other c at least
five. There are 111 choices of a basis support triple and
slot with the first property and 1,317 support triples with
the second. Order the two other bases by nonincreasing price
and try each pair, allowing repetitions. Keep the 1,044,912
cases with total price including |Sᵢₐ| at least 42. The displayed
union never contains more than twenty colours.

This proves that at least four of the original 24 colours
extend, giving distinct colourings. Fewer than three new
bases can always be padded with arbitrary further bases.

Run in this directory with assertions enabled.

    python3 -B seven_plus_three.py

The output gives the number of support triples, candidates
for either of the two other bases, candidates with a marked
slot, triples checked and maximum coverage.

    1877 1317 111 1044912 20
