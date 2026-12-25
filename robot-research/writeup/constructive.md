Looking for a system below 31
=============================

[write-up](README.md) | [results](../README.md) | [index of ideas](../IDEAS.md)

Nothing with at most 30 rays was found.  All of this is evidence that 31
is the minimum, not proof.

Inside fixed sets of rays
-------------------------

31 is the exact minimum among the integer rays with coordinates up to 4,
and 33 inside a 289-ray set over Q(sqrt 2).  Nothing up to 30 in several
small sets over Q(sqrt 3), Q(sqrt 11) and Q(sqrt 13) and in 184
one-parameter sets ([round 2](../notebook/02-left-field.md), thread 19).
Kernaghan has the first two for smaller sets, and whole families of
coordinates ([literature](literature.md#rigidity-and-families)).

Systems as glued incidence theorems
-----------------------------------

![A spherical triangle with its altitudes, and the same configuration as the Petersen graph](img/petersen.svg)

 * Call a squarefree graph of minimum degree 3 a *theorem* if it embeds
   generically with one more degree of freedom than the count 2n - 3 - m
   predicts.  There is 1 on 10 vertices (the Petersen graph: three rays,
   their cross products, and the altitudes), none on 11 to 13, 2 on 14
   and 9 on 15.  Numerical.
 * These 12 cover every ray and edge of the 18 systems tested other than
   Peres 33, which contains only three Petersen graphs.  Conway-Kochen
   31 contains 39 copies of 6 of them (only one is a Petersen graph); 3
   cover its rays, 6 its edges.
 * Of the 1104 candidates of orders 25 and 26, 1097 contain none.
 * As a generator: from 247,664 seeds (triangles with cosines from 100
   algebraic values, field grids, specialised theorems), closure under
   cross products up to 180 rays, then the exact smallest non-colourable
   subset.  3167 non-colourable sets, none with a non-colourable subset
   of at most 30 rays.  Conway-Kochen 31 comes out of 539 seeds.
 * By-products, checked in exact arithmetic: Kochen-Specker sets with 37
   rays over Q(sqrt 2, sqrt 3), 39 over the cubic field of discriminant
   -23, 43 over Q(sqrt 5).  Minimal within their closure only.

![Three copies, the Petersen graph and two of a theorem on 14 rays, that together contain all 31 rays of Conway-Kochen](img/glued-theorems.svg)

![Three rays grow to 6, 15, 43 and 301 under cross products; the last set contains Conway-Kochen](img/closure.svg)

Near the known systems
----------------------

22 December, unreviewed.  Let C be the system of Conway and Kochen.  A
Kochen-Specker system with at most 30 rays, however it is rotated
against C, has

 * at least 7 rays that are not in C (so at most 23 in common), and
 * at least 4 rays that are orthogonal to at most one ray of C.

For the system of Peres and at most 32 rays the second statement also
holds, and the first with 6 instead of 7.  Computed by SAT with exact
geometry; it is evidence that 31 is a local minimum and says nothing
about systems far from C.

![Of 30 rays at most 23 are in common with Conway-Kochen and at least 7 are new](img/near-known.svg)

Details: [round 9](../notebook/09-known-systems-and-gadgets.md), sources
in `../experiments/local-minimality/`.

Following the error
-------------------

A graph on 30 vertices (graph 57 of `../data/symmetric/open_all.g6`,
refuted by Singular) can be drawn with all 66 edges within 0.42 degrees
of a right angle.  A local search that lowers this error while keeping
the graph uncolourable found no system with 30 rays; the least error is
0.039, on a set with 26 rays of Conway-Kochen.  It also misses
Conway-Kochen itself when started blind at 31, so this is weak evidence
([round 10](../notebook/10-near-misses.md)).

![The near miss on 30 rays on the sphere, and the least error of every candidate by order](img/near-miss.svg)
