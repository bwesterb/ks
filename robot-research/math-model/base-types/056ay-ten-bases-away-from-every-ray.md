# Every ray misses ten bases through order thirty

**Theorem, computer-assisted.** Let at most thirty distinct
real rays in dimension three form an uncolourable family. Count
all geometric bases, even if the original list imposed fewer
constraints. **Every ray lies outside at least ten bases.**
Equivalently, if T counts bases and r(v) is the multiplicity
of a ray then r(v) ≤ T−10.

In particular a ray-critical uncolourable family of 30 rays
with twelve geometric bases has exactly six ordinary rays
and 24 private rays. By [056w](056w-twenty-seven-extra-pairs.md)
it needs at least **27 perpendicular pairs outside the bases**,
hence at least 63 perpendicular pairs in all.

## 1. The last case

By [057zl](../large-stars/057zl-no-four-at-thirteen.md) the only
open case is order 30 with exactly twelve geometric bases.
Impose all geometric constraints. Pass to an inclusion-minimal
uncolourable subset. Every basis remains by
[056x](056x-twelve-through-thirty.md), since the minimum count
is twelve. If the order has dropped then 057zl applies directly.
We can therefore assume ray criticality and order 30.

Suppose X occurs in three bases. Call these the wings.
As in [056ag](056ag-flatness-at-twenty-nine.md),
[056v](056v-two-nonorthogonal-high-stars.md) leaves only one
such X, all other rays occurring once or twice. Call these
private and ordinary respectively. The 36 occurrences include
four ordinary rays, each counted twice.

Each wing contains at most one ordinary ray by
[056o](056o-no-three-two-two.md) and all ordinary neighbours
of X belong to wings by
[056z](056z-an-extra-pair-of-three-and-two.md). Let H count
them. Let b count the bases missing X but containing a neighbour
of X. Then

    b = H + number of extra neighbours of X,     2 ≤ b ≤ 3.

Each ordinary neighbour contributes one basis and every extra
neighbour is private. The lower bound is 056v §1. For the upper
bound use [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md),
since at least six bases avoid X and all its neighbours.

The nine bases away from X give 4−H ordinary rays nonorthogonal
to X. By [056ar](056ar-transferring-nine-bases.md) there are
at most three such rays. Combine H ≥ 1 with the exclusion of
H = 3 by [056ad](056ad-three-ordinary-mates.md). Thus

    H ∈ {1,2},          b ∈ {2,3}.

## 2. Four calculations

Use [056af](056af-three-sides-and-two-ordinary-mates.md)
without changes. In every case there is a wing (X,Y,Z) with
Y ordinary and Z private. Among these wings maximise the
number of ordinary rays nonorthogonal to X that are perpendicular
to Y or Z, breaking ties by maximising k(Y)+k(Z) as in 056af.
For H = 1 the choice is unique. The plane normal to X has
b−1 sides in that frame. The other two planes each have one
or two. The number of repeated interiors lies between zero and
4−H inclusive.

Run the existing [driver](ordinary_mates.py) in this directory
with a C++20 compiler and assertions enabled.

    python3 -B ordinary_mates.py 2 30
    python3 -B ordinary_mates.py 3 30

The arguments are b and order, with optional third argument
selecting H.

| H | b | Forms | Nodes | Unresolved leaves |
|---:|---:|---:|---:|---:|
| 1 | 2 | 131,055 | 513,757,271 | 0 |
| 1 | 3 | 62,408 | 160,723,887 | 0 |
| 2 | 2 | 10,419 | 877,753,507 | 0 |
| 2 | 3 | 10,451 | 479,688,275 | 0 |

All four cases fail. This completes the multiplicity bound.
For the stated ray-critical consequence every ray occurs and
the 36 basis occurrences exceed the order by six, giving
six ordinary rays.
