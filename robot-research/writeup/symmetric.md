Symmetric systems
=================

[write-up](README.md) | [results](../README.md) | [index of ideas](../IDEAS.md)

**A Kochen-Specker system with at most 29 rays has no non-trivial
symmetry** (computer-assisted, uncertified).  Order 30 is open for
half-turns only.  Nothing like it was found in the
[literature](literature.md#what-was-searched).

Searching only for graphs with an automorphism of prime order p and F
fixed vertices is much cheaper (`../symmetric/`).  That this suffices is
proved in Lean (`../lean-symmetry/`, theorem `symmetryReduction`): a
Kochen-Specker system with a non-trivial symmetry contains a
Kochen-Specker system, with minimum degree 3 and every ray in a base,
that has an automorphism of prime order p whose non-fixed orbits have
size p, with at most 1 fixed ray if p is odd and at most (n+2)/3 if
p = 2.

![Orbits and fixed rays of a rotation by 120 degrees and of a half-turn](img/symmetries.svg)

| order | odd p | p = 2 |
|-------|-------|-------|
| 27 | none | none (F up to 9) |
| 28 | none | none (F up to 10) |
| 29 | none | none (F up to 9) |
| 30 | none for p >= 5; p = 3: 422 candidates, all unembeddable (Singular; msolve on 416, the sign test on the other 6) | open: F = 0, 2, 4 partly run, F = 6, 8, 10 not started (projected 400 core-hours) |

![Which symmetric systems are excluded: everything up to 30 rays except half-turns on 30](img/symmetric-status.svg)

All with confirmed obstructions only.  Smaller orders are covered by the
full search ([lower-bound.md](lower-bound.md)).  The search
program `kssym.cpp` is unreviewed; it is validated against the full
search up to order 22 and on the system of Peres.
