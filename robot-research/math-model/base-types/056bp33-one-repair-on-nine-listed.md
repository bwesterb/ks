# One repair at most for three pairs on nine listed bases

Take nine listed real orthonormal bases in dimension three,
allowing sharing and further unlisted perpendicular triples.
Require one selection per basis and at most one per
perpendicular pair. Suppose prescribing a pole X at one
is impossible. By [027c](../zero-arcs/027c-nine-required.md),
X is absent from the bases. Orient active rays, those
nonorthogonal to X, towards X.

In each basis meeting X⊥, the two active slots form a pair.
A blocker of a slot is an active perpendicular ray occurring
in a basis disjoint from that basis. A repair is available
on one side of the plane of a pair if some endpoint lacks
blockers on that side. Count one repair per pair per side.
As in [056ae](056ae-blockers-on-both-sides.md), one may
discard perpendicularity constraints between active rays
outside common bases while preserving impossibility and
use only retained blockers.

**Theorem, computer-assisted.** If the number k of pairs
is at most three then at most one repair is available.
Equivalently, both endpoints need blockers on both sides
at every pair except possibly one. Even there the endpoints
need blockers on a common side.

This extends the geometric conclusion of
[056bp22](056bp22-three-pairs.md) to arbitrary lists.
For instance, take any uncolourable list of T bases with a
ray in exactly T−9 of them. Prescribe it at one and use
the other nine. If no more than three of the nine meet its
perpendicular plane, the one-repair bound holds on those
nine directly.

## Proof

Use the monotone azimuth arcs of 056bp22 with 72 subintervals
and activations 0 through 35. Keep the same change to width
one at heights at least 1−e/72 for positive activation
index e. The argument of 056ae §§2–4 includes the case of
repairs on opposite sides of one pair. With two repairs
it gives

    (9−k)L + (k−1)B − 7P ≤ m C,

where m counts distinct retained active perpendicularities
witnessed across disjoint listed bases. The verified table
has

    L = 89239111960,      B = 87851090311,
    C = 364703444,        P = 100000000022.

| k | Left side divided by C exceeds | Minimum m |
|---|---:|---:|
| 1 | 38.14 | 39 |
| 2 | 34.34 | 35 |
| 3 | 30.53 | 31 |

But m is at most the number of such contacts in the full
geometry, which is at most 30 by
[056bp32](056bp32-prescription-at-thirty-one.md).
Indeed a selection in the full geometry would also work
with any discards.

Run `python3 -B three_listed.py` in this directory.
[The checker](three_listed.py) verifies the
[table](arcs_three_listed.txt) with the integer test of
[027b](../zero-arcs/check.py) and checks monotonicity.
The continuous overlap verification visits 12,946 nodes
to depth 11. For regeneration use the procedure in 056bp22
with 72 subintervals, maximizing 6L+2B−30C. The rounding
scale, sampling and 50,000-unit overlap allowance are
unchanged. No optimization claims are required for the proof.
