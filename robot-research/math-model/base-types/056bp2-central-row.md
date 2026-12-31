# A threefold forced one leaves every basis a private slot

Use ten geometric bases on distinct real rays in dimension
three and impose all perpendicular pairs. Suppose a ray u
occurring three times is forced to one.

**Theorem, computer-assisted.** Every basis has a private
slot, meaning a ray occurring just once. In particular three
pairwise disjoint bases cannot supply one ray each forming
another orthogonal triple.

Call the three bases through u wings and the remaining seven
bases rows. Every mate of u in a wing occurs just once by
[027c](../zero-arcs/027c-nine-required.md), since it cannot
be selected. Dropping rays outside the ten bases loses nothing,
as one may give them zero. The bases cover at least 25 rays by
[056bq](056bq-ten-forcing-one.md). Thus at most three repetitions
are available among the 21 row slots.

## 1. Two blockers per slot

In the presence of a private slot in row R, omit R and give
u and an arbitrary second ray zero. This works by
[056by8](056by8-threefold-and-another-ray.md). The other
nine bases are exactly the geometric bases on their union.
If the second ray is absent there, restore it at zero.

In particular any **private** slot in R requires at least
two distinct perpendicular rays outside R other than u.
Otherwise prescribe its only such blocker at zero, or any
second ray if it has none. If R is already met we have a
colouring with u zero. Otherwise restore its private slot
at one. Both conclusions are impossible.

There is also a version for **all** slots in R, useful when
testing formal selections. Take one slot per wing other than
u and one per row. Only forbid simultaneous choices at the
ends of retained contacts between disjoint original bases.
If such a selection is impossible, every slot of R needs
at least two distinct blockers across these contacts. Indeed
use the same omission with the sole blocker at zero, then
restore just this slot in the formal problem. Repetitions
need not choose consistently. The initial slot problem
with every such contact is impossible by
[056al §1](056al-splitting-repeated-slots.md), since an odd
incidence cycle needs at least five distinct repeated eligible
rays. Three distinct bases cannot form such a cycle on
three joining rays.

## 2. A forced arrangement of contacts

Suppose a row F has no private slot. Write F = (x₀,x₁,x₂).
All repetitions are now used. Each xᵢ occurs once more
in a row Bᵢ, and the remaining three rows Cⱼ share no rays
with any other basis.

Each xᵢ is perpendicular to at most one wing mate, by
uniqueness of the common perpendicular with u. If it has
one, omit that wing and choose the opposite mate, requiring
also the eight bases other than F and the omitted wing.
If it has none, omit any wing and choose either of its
mates. This is possible by 027c, and gives u zero. No xᵢ
can be selected, since then F would already be met.

Restore F with the designated xᵢ, deselecting the other
winner in Bᵢ. A conflict is necessary. It cannot be at a
wing by the choice just made. Nor can it be at Bⱼ for
j ≠ i. The bases Bᵢ,Bⱼ already have the unique possible
contact xᵢ,xⱼ, and xⱼ was not selected. Thus xᵢ
has a contact into a C row.

Between F and any C row at most one contact is possible.
Relabel to obtain exactly the contacts xᵢ to cᵢᵢ in Cᵢ.
Each is necessary even if all other constraints remain,
as proved by the restoration above.

Each of the two private slots in Bᵢ has at most one
neighbour among the wing mates. It has none in F outside
Bᵢ, since that would identify it with another slot of F.
Its only possible contacts to the other rows are into the
two Cⱼ with j ≠ i. Indeed the contacts to Bⱼ and Cᵢ are
already used by xᵢ. Thus §1 forces the following pattern.

* Name the two slots yᵢⱼ for j ≠ i. Each has one contact
  to a slot cᵢⱼ of Cⱼ and one to a wing mate. The wing
  mates for the two slots are in different wings, since
  otherwise there would be two contacts to the same wing.
* Each of the two contacts at yᵢⱼ is necessary. In the
  omission of §1 set the other blocker to zero and restore
  yᵢⱼ. This violates only the indicated contact.
* In Cⱼ neither of the two cᵢⱼ for i ≠ j can equal cⱼⱼ.
  Such a slot and xᵢ would be two common perpendiculars of
  yᵢⱼ and xⱼ. The two cᵢⱼ themselves may coincide.

## 3. Checking the remaining possibilities

The [checker](three_wings_centre.cpp) uses actual rays with
the specified repetitions. No formal relaxation from §1 is
needed. Assign the six wing mates at the y slots up to
permuting wings and reversing each independently. In each
C row try the two possibilities in the last bullet of §2.
Check for squares and additional triangles.

Keep the fifteen necessary contacts of §2. Optional contacts
relevant at u zero join different C rows, or join a wing mate
to an x or a C slot. Choose an inclusion-minimal subset of
these still preventing selection. The two-blocker test of
§1 still applies to every C slot by using the original geometry
for the omission, then checking only retained contacts on
restoration.

Try all eight wing choices, all three choices in F, both
private choices at each B row still needing a selection, and
all choices in C rows. For each trial record the optional
contacts it violates. Every trial violating no necessary
contact must be hit. For each of the fifteen necessary
contacts a trial violating just this one must remain, by
§2. Likewise every chosen optional contact must still have
a trial violating it alone, by minimality.

Branch on a shortest unhit list, excluding earlier alternatives
on later branches. Reject squares and additional triangles
after each contact. Apply
[squared-cosine intervals](../squared_intervals.hpp) at
depth one to the covers.

Run here with assertions enabled.

    g++ -std=c++17 -O3 -march=native three_wings_centre.cpp -o /tmp/three_wings_centre
    /tmp/three_wings_centre

There are 2,560 starting patterns, 1,947 after squares
and triangles, all 1,947 with nonempty lists, 1,550,063
search nodes and 21,732 interval tests. None survives.
