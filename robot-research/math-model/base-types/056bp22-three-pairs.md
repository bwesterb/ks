# One repair at most when three or fewer bases meet the plane

Prescribe a pole v at one on nine listed real bases in
dimension three. Require one selection per basis and
at most one on each perpendicular pair. As in
[056ae](056ae-blockers-on-both-sides.md), call rays
perpendicular to v horizontal and all other rays active.
One can discard constraints between active rays sharing no
listed basis if selection remains impossible.

Suppose selection fails. By
[027c](../zero-arcs/027c-nine-required.md), v is absent.
Each listed basis meeting the horizontal plane loses one
ray, leaving a pair of options. Let k be the number of such
bases. On a given side of the plane of a pair, one repair
is available if some endpoint has no blocker on that side.
Blockers are active rays perpendicular by a retained
constraint and occurring in a basis disjoint from the
given basis. Count at most one repair per pair per side.

**Theorem, computer-assisted.** With two available repairs,
the number m of distinct retained active contacts witnessed
across disjoint listed bases satisfies

| k | 1 | 2 | 3 |
|---|---:|---:|---:|
| Minimum m | 37 | 34 | 30 |

In particular if the nine bases are exactly the geometric
bases on their union, then **two repairs force k ≥ 4**.
Indeed [056bp21](056bp21-thirty-contacts.md) gives at most
29 contacts in the full geometry, and any retained active
contact counts among them. Equivalently, for k ≤ 3, at both
endpoints of every pair there must be blockers on both sides,
with at most one exception. Even in the exceptional pair
there is a side supporting blockers at both endpoints.

## Monotone widths

Use the proof of 056ae §§2–4 with a new table having 60
subintervals and activation indices e = 0,…,29. For each
positive e set the normalized width to one for squared
height at least 1−e/60 as there. This preserves
monotonicity and adds no overlap for perpendicular rays,
because the other squared height is then at most e/60.

Two repairs give

    (9−k)L + (k−1)B − 7P ≤ m C,

including when the repairs are on opposite sides of one
pair. The new [table](arcs_three_pairs.txt) gives

    L = 89336459118,    B = 87916514782,
    C = 397940871,      P = 100000000012.

The left side divided by C is greater than 36.91, 33.35
and 29.78 respectively. The table follows by integrality.
Run in this directory

    python3 -B three_pairs.py

The [checker](three_pairs.py) calls the integer verifier
of [027b](../zero-arcs/check.py) and checks monotonicity.
The continuous overlap verification visits 10,024 nodes
to depth 11. The arithmetic proof is independent of
the optimizer used to find the data.

For regeneration, I maximized 6L+2B−29C at total weight
one, using the knot constraints of 027b, nondecreasing
widths, and linear cuts at sampled violations of the
overlap inequalities between knots. For cuts I checked
the 63 positions 1−(1−j/64)², j = 1,…,63 on each segment
with the other coordinate fixed at a knot. I scaled by
10¹¹, rounded the weights and overlap bounds up and the
widths to nearest integers, clipped widths to their row
weight, took prefix maxima and added 50,000 units to each
overlap bound before verification.
