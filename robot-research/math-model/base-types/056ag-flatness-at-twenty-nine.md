# Flatness at order 29 with twelve bases

Consider a ray-critical uncolourable family of 29 distinct
real rays in dimension three with exactly twelve geometric
bases. Impose every perpendicular pair and every geometric
basis.

**Theorem, computer-assisted.** Every ray occurs in one or
two bases. Exactly seven of them occur twice. Thus the
incidence pattern must be among the [53 flat patterns](../flat-data/flat12.txt)
before testing the further perpendicularities.
[056t](056t-twenty-five-extra-pairs.md) now gives at least
25 extra pairs, hence at least 61 perpendicular pairs in all.

## 1. Reduction to two sides

Every ray occurs in a basis by criticality, and the maximum
multiplicity is at most three by
[027c](../zero-arcs/027c-nine-required.md). Suppose X has
multiplicity three. Call its three bases the wings. No other
ray has multiplicity three by
[056v](056v-two-nonorthogonal-high-stars.md). Call the rays
of multiplicity two ordinary and those of multiplicity one
private. The 36 occurrences therefore include five ordinary
rays, each counted twice.

Each wing contains at most one ordinary ray by
[056o](056o-no-three-two-two.md). Every ordinary neighbour
of X belongs to a wing by
[056z](056z-an-extra-pair-of-three-and-two.md). Thus if H
counts the ordinary neighbours of X then H ≤ 3. Use b for
the number of bases away from X containing a neighbour of X.
By [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
at least six bases miss X and all its neighbours. Hence b ≤ 3.

By [056ar](056ar-transferring-nine-bases.md) at most three
ordinary rays are nonorthogonal to X. These are precisely
the ordinary rays outside all three wings.
This gives 5−H ≤ 3. We have H ≠ 3 by
[056ad](056ad-three-ordinary-mates.md), so H = 2.
By [056af](056af-three-sides-and-two-ordinary-mates.md)
X has no extra neighbour. Since the two ordinary neighbours
occur again in distinct bases, b = 2.

## 2. Last calculation

Use the projection search and choice of wing of 056af exactly
as stated, now for b = 2. In particular the plane normal to X
has s₁ = 1 side in the projection frame. The side uses the
other ordinary neighbour of X. Each of the
other two planes has one or two sides.

Run `python3 -B ordinary_mates.py 2 29 2` in this directory
with a C++20 compiler and assertions enabled. The
[driver](ordinary_mates.py) arguments are b, order and H.

| Order | H | b | Forms | Nodes | Unresolved leaves |
|---:|---:|---:|---:|---:|---:|
| 29 | 2 | 2 | 68,693 | 206,747,434 | 0 |

This excludes the last possibility for X. Without X the
36 occurrences give exactly seven ordinary rays.
