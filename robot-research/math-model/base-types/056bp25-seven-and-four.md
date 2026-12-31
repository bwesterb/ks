# Four arbitrary additions to a complete seven

**Theorem, computer-assisted.** Start with seven pairwise
disjoint real orthonormal bases all in contact. Require
their four transverse bases too. Any **four** further bases
can be required simultaneously, still admitting a colouring
respecting all perpendicular pairs. There is no ray bound.

Consequently an uncolourable family lacks a complete seven
on disjoint bases if either

* there are at most **fifteen geometric bases**, or
* there are at most **eleven listed bases**, with arbitrary
  further geometric bases.

In the second case we can simply require all four transverse
bases as well as the original list. Set any unused rays to
zero. These conclusions improve the range of
[056bp24](056bp24-seven-and-three.md) by one. That note
retains a stronger multiplicity result for three additions.

## 1. Distinguish one of the four bases

Use the unique old configuration of
[056bp23](056bp23-seven-with-all-contacts.md), including its
eleven bases on 21 rays. Keep the 24 colourings hitting all
eleven. A slot in a further basis is available for a colour
if none of its old perpendiculars is selected. Availability
of an old ray means it is already selected.

We use the support triples in 056bp24 §1. A slot's support
is the set of old rays perpendicular to it. An old slot can
be recognized from this support since it includes at least
two distinct old rays, determining their common normal.
There are 1,704 possible triples with no old slot, 153 with
one and nine with two. The eleven triples with three old
slots are redundant. If one occurs use 056bp24 directly.

First seek formal choices on the four new bases, one
available ray each, forbidding the at most one contact cell
per **disjoint** pair. Ignore all contacts for intersecting
pairs. The restoration argument in 056bp24 §2, valid for
four bases, recovers a genuine colouring.

For a new basis F let n(F) be the total number of available
slots summed over all 24 colours. Sort support triples by

1. preference for any with at least one old slot,
2. increasing n(F),
3. lexicographically least triple under the order-three
   permutation in [seven_plus_four.py](seven_plus_four.py).

The permutation preserves the old bases and old perpendicular
pairs. Consequently it permutes the 24 colours and all slot
availability tests equivariantly. The checker verifies that
it preserves the list of triples. This symmetry of the
finite test suffices.

Take a first basis B of minimum rank and use the symmetry
to put its triple in least form. Every further triple of at
least that rank is allowed, including repetitions.

If B has an old slot then n(B) ≤ 48, since at most two
slots can be available in any colour. If n(B) > 60 all
four bases have n > 60. Together they lose at most 44
slots over the 24 colours compared to full availability.
Some colour loses at most one. Choose first at a basis
with a loss, or any basis if all are full. At the other
three bases at least two options each remain. Restrict
to two each. At most three contact cells can cover at
most six of the eight tuples. This proves extension in
this case.

## 2. A larger palette

Henceforth n = n(B) ≤ 60. Use one bit per entry of the
expanded palette consisting of a colour and a choice at B.
Make records for each remaining basis F giving its three
availability masks on these entries. Include a record using
the original availability alone. This handles a shared ray
or a missing contact. For a disjoint pair, if the contact
uses an old slot then the two slots can never be available
together. If any old slot in either basis is perpendicular
to a slot of the other, this already accounts for the
unique contact.

Otherwise try each possible contact a in B to b in F, both
slots new. Omit a contact if some old x perpendicular to a
is perpendicular to some old y perpendicular to b. Indeed
a,x,y,b would form a square. For each remaining possibility
delete b whenever a is chosen. There is no need to test
whether the prescribed contacts can all occur together.

On any entry with an available old slot of F, mark **all
three** slots available. A formal solution obtained with
this convention can replace all such choices simultaneously
by the respective selected old slots. They cannot conflict
with each other or any original old-compatible choice.

## 3. Two charges per entry

For each record let D denote entries with no slots, Sⱼ
entries with just slot j, and A entries with at most one
slot. The contacts between the three remaining bases must
be fixed across the whole expanded palette.

As in 056bp24 §2, a failed entry needs an empty domain or
at least two singletons, with one exception. If exactly one
singleton causes failure while all domains are nonempty,
its choice must reduce both other domains to singletons
which then clash. Thus two contacts involve the very same
slot at one basis and different slots in each other basis.
This identifies a unique possible basis and slot, called
the pivot. If there is no such failure any pivot will do.

Give each record a first charge on A and a second charge
on D. At the pivot add Sⱼ to the second mask for the
specified slot j. Every failed entry now receives at least
two charges. A record's price is its total number of charges.

Try all pivots and both other records in nonincreasing
order of the two ordinary prices, allowing repetitions.
Discard branches whose total price cannot reach 2n.
After fixing the pivot and first ordinary record calculate
the entries still needing one or more charges, and those
needing two. The last record must have both masks large
enough and contain the respective sets. The program indexes
records by entry to find such matches. The assertion that
some entry still needs a charge is checked during the run.

For each triple passing the test, collect the slot tuples
in the three remaining bases which are simultaneously
available on **some** expanded palette entry. All such
tuples must be covered by the same three forbidden cells,
at most one per pair. A cell can cover only three of the
27 possible tuples. If at most nine tuples remain, try all
choices of the three cells, allowing even artificial
contacts for missing pairs. No cover occurs.

## 4. Verification

Run from this directory with assertions enabled.

    python3 -B seven_plus_four.py > /tmp/ks-seven-four.in
    g++ -std=c++17 -O3 -march=native seven_plus_four.cpp -o /tmp/ks-seven-four
    /tmp/ks-seven-four < /tmp/ks-seven-four.in

The [checker](seven_plus_four.cpp) reports distinguished
triples tested, records, passes of the two-charge test,
passes with at most nine live tuples, covers and CPU time.
One run gave

    616 4601113 19997 331 0 11.137 CPU seconds

The finite overestimates allow extensions which violate
geometry, but the absence of even these covers proves the
theorem.
