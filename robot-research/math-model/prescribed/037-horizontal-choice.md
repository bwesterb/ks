# A forced zero still allows both choices in its perpendicular plane

Fix a ray v in a finite set of real rays in dimension three. Call the
other rays perpendicular to v **horizontal** and the rest **active**.
Impose every geometric orthogonal pair and triple. One may add arbitrary
horizontal rays, including the particular one to be prescribed.

**Theorem, computer-assisted.** Suppose there are at most 17 active
rays and no colouring with v = 1. Then for any horizontal ray h and
either bit b there is a colouring with v = 0 and h = b.

In particular, suppose a ray u is forced to one on n rays. Every
neighbour v of u has **degree at most n − 19**. Indeed if it had at
most 17 active rays, v = 1 would be impossible while the theorem
would permit u = 0. This consequence also works for a sublist of
constraints forcing u to one, since imposing all geometric constraints
would still forbid v = 1 and u = 0 separately.

This strengthens the extension step of
[030c](../active-extension/030c-eighteen-nonorthogonal.md). The
choice of one horizontal value changes the active transversal one
may need.

## Reduction to a minimum obstruction

With v = 1 one needs independent active rays meeting all active
triples and every orthogonal active pair whose completion is
horizontal and present. Add all missing horizontal completions
and their mates. This imposes all pairs spanning v and preserves
impossibility with v = 1. As in 030c take a smallest contradictory
active subset with its induced contexts. By
[028](../active-rays/028-fifteen-active-rays.md) it has size 15, 16
or 17.

## Fifteen active rays and at most two more

Use the closure R of [030b](../active-extension/030b-extending-the-fifteen.md).
It contains 26 active and 26 horizontal rays, with all completions
in R or at v. Among the 848 colourings with v = 0 either choice
at every old horizontal ray is possible. By the closure argument
every base using an active ray outside R must use two such rays.
There is at most one such base (i,x,y), where x,y are the two
outside active rays. With no such base set the outside active rays
to zero.

If the prescription is outside R, first suppose i is old. Choose
i and set x,y to zero, leaving the prescription free. If i is a
new horizontal ray, use it unless it is prescribed zero, directly
or by its mate. In that case select x with an old colouring avoiding
all its old neighbours, possible by fact 2 of 030b. Its only
horizontal neighbour is i.

Suppose the prescription is in R. If i is a new horizontal ray,
choose it and extend any old colouring satisfying the prescription.
For old i, an endpoint x with no other old neighbour can be used
whenever i is zero. Otherwise both endpoints are in the finite
set B of 692 rays in 030b. For each of the 27 possible bases and
each of the 26 old horizontal rays j the checker verifies

    O(j) ∩ (O(i) ∪ L(x) ∪ L(y)) ≠ ∅.

As in 030b, O means selecting that old ray and L means avoiding
all old neighbours of the indicated new ray. Use the horizontal
mate as j to prescribe zero. This supplies every needed choice.
Any unassigned horizontal pairs can be filled independently,
avoiding the single horizontal neighbour of a selected new ray.

## Sixteen or seventeen active rays in the obstruction

Apply the enumeration and reductions of 030 and 030c. The cases
are the unique order-16 obstruction alone, its seven one-ray
augmentations and the 57 order-17 representatives. If a single
extra ray beyond the order-16 obstruction occurs in no context,
give it zero and use the theorem for that obstruction alone.

For each active ray x let h(x) be its unique horizontal neighbour.
For a pair p spanning v let h(p) be the common horizontal neighbour.
For any independent selection S hitting every active triple, let

    Z = { h(i) | i in S },
    U = { h(p) | p a pair spanning v disjoint from S }.

With v = 0 these require values zero and one respectively. The
tests of 030c exclude perpendicular pairs within S, within Z and
within U, and contacts between S and U. The last condition ensures
Z and U are disjoint.

It suffices to be able to prescribe each h(x) to either value.
Its horizontal mate then has the opposite value. All horizontal
pairs outside these can be assigned freely. In addition to the tests
of 030c impose the following.

| prescription | further forbidden contacts |
|---|---|
| h(x) = 1 | h(x) perpendicular to an element of S or of U |
| h(x) = 0 | h(x) perpendicular to an element of Z, or x perpendicular to an element of U |

For the bottom right test, x being perpendicular to a horizontal
ray means exactly that the latter ray equals h(x). Thus these are
precisely the additional conflicts to exclude. Two normals defined
using a common active ray coincide and cannot be perpendicular.

The checker allows every potential pair spanning v as in 030c.
For each graph and prescription it seeks a selection S valid for
all placements. This time it allows adding independent vertices
after meeting all active triples. Success requires interval
refutations for every possible conflict, including extra edges
of a real placement. Failure to find a selection would be
inconclusive. All cases succeed.

| family | depth 1 | depth 8 | depth 34 |
|---|---:|---:|---:|
| 16 alone | 1 | 0 | 0 |
| 16 with one more | 7 | 0 | 0 |
| 17 minimal | 29 | 21 | 7 |

The table shows the first successful depth for **all** prescriptions
of a graph. For order 16 an isolated unused label is kept so that
the horizontal indices agree with the order-17 routines.

## Reproduction

Verify 030b and 030c as described there. Reuse the order-17 search
log from 030c, or give all five split logs in order. With Python
3.10 or later and a C++17 compiler, from this directory run

    python3 -B horizontal.py /tmp/ks-ctx17

The script checks the 702 intersections for the closure and prints
the three depth distributions. It imports the interval and enumeration
routines of the earlier proofs. The computational dependencies and
scope of the search are the same as in 030c.
