# At twenty active rays each one is essential through eleven bases

Let a finite uncolourable family of distinct real rays in
dimension three have all its geometric bases and pairs. Fix
any direction X, which we adjoin if necessary. Call the rays
of X⊥ horizontal and the rays outside X and X⊥ active.

**Theorem, computer-assisted.** Suppose at most eleven bases
miss X and exactly twenty rays are active. **After deleting
any one active ray there is a colouring selecting X.** The
same holds for any larger deletion of active rays.

Only the original horizontals are required here. In particular
one must count the bases made by any further horizontals before
applying the theorem. There is no order or criticality hypothesis.

## 1. One basis is left to add

Give X one and the horizontals zero. The active problem asks
for a pairwise nonorthogonal selection hitting all active
triples and each pair made by deleting a horizontal from
a basis missing X. Call these the contexts. Every active ray
belongs to one. Otherwise deleting it leaves an uncolourable
family, since we could restore it at zero. That contradicts
[030i](030i-twelve-at-any-order.md) at nineteen active rays.

Suppose deletion of an active ray still leaves the active
problem contradictory. Pass to a smallest contradictory
subset of the remaining vertices, keeping all induced active
triples and induced required pairs. There are at most ten
contexts, and by
[091w](../cubic-zero/091w-twenty-active-at-nine-bases.md)
there are exactly ten. Thus we started with eleven and
exactly **one** context uses any of the omitted vertices.
It contains them all, since each is covered.

* Through eighteen vertices, [091g](../cubic-zero/091g-ten-contexts-through-eighteen.md)
  gives just the eighteen-vertex diagram of
  [091](../cubic-zero/091-ten-bases-forcing-zero.md).
  Take the defining incidences as in [030f §1](030f-all-nineteen-are-essential.md).
* At nineteen vertices use the diagrams of
  [030g §2](030g-ten-at-equality.md) before the final test with
  X at zero. They retain all active triples. No required
  pair could be removed in obtaining them, by 091w. Extra
  active perpendicularities may have been dropped.

The new context is either a pair spanning X with its
horizontal normal or an active triple. With two omitted
vertices use them both. With one omitted vertex take every
old partner outside the required matching for a new pair,
or any two old vertices with no recorded common neighbour
for a new triple. A pre-existing common neighbour would
have to be the new vertex. At insertion of a new edge keep
exactly the recorded old triangles, and reject a common
active neighbour accompanied by any other common neighbour
of two active vertices. Two formal horizontal labels may
coincide.

## 2. Try X at zero

Use the simultaneous conflict test of 030g §3, now on the
twenty vertices. All required pairs are known because we
used eleven contexts. Other active perpendicular pairs can
still occur, even ones spanning X with absent normal.

For any independent selection on the retained edges meeting
all active triples, every missed required pair needs its
horizontal normal at one. Every selected active vertex needs
its horizontal neighbour at zero if present. Conflicts can
only be perpendicular selected vertices, a selected vertex
perpendicular to a forced one, perpendicular forced ones,
or perpendicular forced zeros. This includes a normal
forced both ways. With none of these conflicts, fill in
the horizontal matching complementarily and give all
remaining free horizontals zero.

For every selection, require at least one of its possible
conflicts and test them simultaneously. The interval checks
use the same graph conventions as 030g. The first count
below is after the discrete checks upon insertion, the
second after the depth-one interval filter.

| Old vertices | Diagrams | Added context | Tried | Retained |
|---:|---:|:---|---:|---:|
| 18 | 1 | pair | 1 | 1 |
| 18 | 1 | triple | 18 | 18 |
| 19 | 23 | pair | 219 | 219 |
| 19 | 23 | triple | 566 | 385 |

All **623** retained cases closed. This contradicts
uncolourability with X at zero, proving the theorem.
Further deletions follow by restricting the colouring.

Run [twenty_delete.py](twenty_delete.py) here with assertions
and a C++20 compiler. The optional five logs are the classifier
outputs of 030g in increasing pair count, starting with 091m
for four pairs. Omitting them also reruns the classifiers.

~~~bash
TMPDIR="$HOME/tmp" python3 -B twenty_delete.py --logs k4 k5 k6 k7 k8
~~~

## 3. Extra pairs visible from the pole

Every active ray belonging to just one context has an extra
**active** perpendicular neighbour. Delete the ray and select
X. If any remaining slot of its context is selected, restore
the deleted ray at zero. Otherwise it can be restored at one
unless such an active neighbour blocks it.

More generally, an active ray v needs an extra active neighbour
if all its active mates are private, meaning they occur in
only one context. Delete v and restore it at one, erasing
any selected private mates. The same conclusion holds if v
has exactly one shared active mate and their common context
is a triple. Delete the third, private slot of that triple.
Unless both other slots are zero it can be restored at zero.
Otherwise select v and erase private mates in its other
contexts. This argument needs a third slot in the last case.

For instance on 29 rays any threefold X with two extra
neighbours at fourteen bases has twenty active rays and eleven
bases away. A private ray with just one extra neighbour y
in X⊥ is impossible. Indeed the private ray is active, since
two perpendicular horizontals form a basis with X. The same
test works at a twice-used X with four extra neighbours at
thirteen bases, and a fourfold X with none at fourteen.
