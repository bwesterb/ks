# Two ordinary mates at a threefold ray, three sides

Consider a ray-critical uncolourable family of 29 distinct
real rays in dimension three with exactly twelve geometric
bases. Impose all perpendicular pairs and all geometric bases.

**Theorem, computer-assisted.** Suppose X occurs three times
and has exactly two ordinary mates on separate bases. An
ordinary ray occurs twice, a private ray once. Then X has
**no extra neighbour**, where an extra pair is a perpendicular
pair lying in no common basis.

We use the projection search of
[056ad](056ad-three-ordinary-mates.md) with a different
choice of coordinates. The method also applies at 30 rays
and with one ordinary mate.

## 1. Choosing a wing

Call the bases through X wings. All rays besides X have
multiplicity at most two by
[056v](056v-two-nonorthogonal-high-stars.md). All ordinary
neighbours of X are mates by
[056z](056z-an-extra-pair-of-three-and-two.md). Let H count
the ordinary mates of X, each in a different wing. The number
of other ordinary rays is therefore 34−N−H at order N.
They are **active**, meaning nonorthogonal to X.

A side relative to X is a basis missing X but containing
a neighbour of X. Let b count the sides. Each contains
exactly one such neighbour and

    b = k(X) = H + number of extra neighbours of X,

using the notation of
[056y](056y-the-cost-of-a-common-mate.md).
By [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
at least six bases avoid X and all its neighbours. Thus
b ≤ 3. In the case of the theorem we need to exclude b = 3.

Choose a wing (X,Y,Z) with Y ordinary and Z private. Among
such wings **maximise d**, the number of active ordinary rays
perpendicular to either Y or Z. Break ties by maximising
k(Y)+k(Z) as in 056ad. The initial forms for this frame give
d exactly since all neighbours of its three axes are already
specified.

Every active ordinary ray counted by d is a plane normal,
and all active ordinary rays not counted by d are repeated
interiors. Thus this choice minimises the number of interior
repetitions. Equivalently, d = 34−N−H−p in the notation of
056ad, where p is the number of repeated interiors.

## 2. Changes to the search

Use the forms and projection bounds of 056ad §§1–3, setting
`support=True` in [mate_projection.py](mate_projection.py).

* By 057zh, k(v) ≤ 6−r(v) on every ray v. For the frame
  axes the bounds become 1 ≤ sᵢ ≤ 2, using the side counts
  of 056ad. Indeed the numbers of bases avoiding the
  respective axes and their neighbours are 8−sᵢ. In
  particular s₁ = b−1. None of the rules at t = 5 apply.
* For every other wing (X,Y′,Z′) with Y′ ordinary count its
  active ordinary neighbours at Y′ and Z′. This lower bound
  on its final count can never exceed d. As soon as it reaches
  d we also require k(Y′)+k(Z′) ≤ k(Y)+k(Z), using the
  current lower bounds on the left. At the forms stage we
  may count just the active ordinary mates of Y′. If their
  number is j, the other wing needs at least max(1,j) sides
  in the plane normal to Y′ and one in the plane normal to
  Z′, exactly as in 056ad §1.

All other tests and the search for pairs blocking each possible
colouring are unchanged. The [row ordering](row_priority.py)
prefers new pairs incompatible with many currently available
pairs and needed by few initial constraints. This breaks ties
between short rows, without removing branches.

## 3. Reproduction

Run `python3 -B ordinary_mates.py 3 29 2` in this directory
with a C++20 compiler and assertions enabled. Arguments are
b, N and H. The [driver](ordinary_mates.py) compiles the
same projected search as 056ad with these changes.

| Order | H | b | Forms | Nodes | Unresolved leaves |
|---:|---:|---:|---:|---:|---:|
| 29 | 2 | 3 | 63,617 | 113,040,380 | 0 |
