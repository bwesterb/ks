# One full triple and ten binary pairs always extend

**Hand theorem.** Fix a real ray x in dimension three. Impose
all perpendicular pairs and require exactly one selection in
each of at most **eleven** listed orthogonal triples. Suppose
at most one listed triple consists entirely of rays distinct
from x and nonorthogonal to it. Then x can be selected.

This extends [056ah](056ah-one-full-triple.md). Only its §1
on projection chains is needed. The key is to trace just the
long options reachable from each root. Very few options can
be reachable from all three roots. This follows by lifting
their planar directions from the circle to the real line along
a tree of projections.

## 1. Counting reachable pairs

Use the notation of 056ah. Keep x vertical, use active slopes
and keep the possible full triple. If there is none, choosing
the short option of each binary pair suffices. Otherwise write
a,b,c for the three slopes in that triple, called roots. We
have at most ten binary pairs. Order them by nonincreasing
length of their long options Tᵢ, and write Sᵢ for the short
options, breaking ties arbitrarily. Repeated pairs are dropped.

Suppose x cannot be selected. Each root r is impossible with
the binary pairs alone, since choosing it would meet the full
triple. For k binary pairs, the projection bound 056ah (1)
gives

    h(r) = 1/(1+|r|²) ≤ cₖ = pₖ/(1+pₖ),
    pₖ = cos(π/(k+1))^(k+1).

An obstruction needs k ≥ 2. Here is a strictly upper table for
cₖ, again by replacing the cosine by 1−t²/2+t⁴/24 for
t = 3.14/(k+1).

| k | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Bound | .113 | .201 | .258 | .297 | .3254 | .347 | .364 | .3773 | .389 |

In particular the roots all have length greater than one.
Make directed edges into Tᵢ from the roots or earlier Tⱼ
perpendicular as rays to Sᵢ, that is, with slope dot product
−1. Every such edge is an orthogonal projection of planar slopes.
Treat a root and a coincident long option as separate vertices,
with the corresponding identity projection included.

Write kᵣ for the number of long options reachable from r.
Then **h(r) ≤ cₖᵣ**. Indeed retain just the reachable pairs.
If a selection including r were possible on them, restore
all the others using their short options. Their only possible
conflicts are with r or an earlier long option. Equality in the
length product lower bound one for a conflict would require the
very partner of the short option. But a retained selection
conflicting with a restored option would make that pair reachable.
This proves the assertion.

Attach to each Tᵢ the labels of the roots that reach it.
The first long option has at most one label. A short option
perpendicular to two of the three roots would be their third
root, impossible by length.

## 2. Lifting a tree of projections

Suppose Tⱼ has all three labels. Take a directed path to it
from each root. At each vertex other than Tⱼ keep just one
outgoing edge from these paths, then keep the routes from
the roots. All still lead to Tⱼ since indices strictly increase.
We obtain a tree with at most j long options and three roots.

Lift the planar directions on this tree to real angles by
choosing the signed turn strictly between −π/2 and π/2 at
every edge. This is possible since every edge is a nonzero
projection and there is no cycle. Name the roots with smallest
and largest lifted angle a and b. Set

    R = |a| |b|,       α = arccos(1/R).

The smaller angular separation between a and b is π−α
because a·b = −1. All three root directions have pairwise
separations strictly above π/2. Hence they do not fit in
a closed semicircle. The difference of the extreme lifted
angles must therefore be at least **π+α**.

The path in the tree between those roots has at most j+1
edges. Indeed it can contain only the two roots and at most
j long options. Its turns θ, taken in absolute value, satisfy

    Σ θ ≥ π+α,             ∏ cos θ = |Tᵢ|²/R ≥ 1/R,

where Tᵢ is the first common vertex of the routes from a,b.
This product follows by telescoping the ratios of lengths
towards their common vertex. Thus for any upper bound d on
the number of edges of the path, Cauchy–Schwarz and
−2 log cos θ ≥ θ² give

    (π+α)²/(2d) + log cos α ≤ 0.                                  (1)

Here are two useful contradictions to (1).

| d | If R ≤ |
|---:|---:|
| 10 | 2.35 |
| 11 | 2.17 |

Indeed for each d the left side is concave in α, and positive
at zero. For the other endpoint α = arccos(1/R₀) with R₀
the entry in the table, we have α > 1 since cos 1 > 1/2.
At this endpoint positivity follows from

    exp(4.14²/(2d)) > R₀,

by the series through the fifth power. This proves both
contradictions.

## 3. The length count closes

If every root has h ≤ M < 1/2, with M ≥ 1/3, then

    R² = 1 + h(c)/(h(a)h(b)) ≤ 1 + 1/(1−2M).

Indeed the three heights h sum to one. The product in the
denominator is at least M(1−2M) by expanding
(M−h(a))(M−h(b)) ≥ 0.

First take M = .389 from §1, giving R < 2.35. By the first
row of §2 the first nine pairs can each have at most two
labels, and the first has at most one. Hence

    kₐ + k_b + k_c ≤ 1 + 8·2 + 3 = 20.

A sum at most nineteen would already be impossible. The
upper table in §1 is increasing with decreasing first
differences, so its values for fixed total are maximised by
equalising the three indices as far as possible. But

    2·.3254 + .347 < 1

for the split 6,6,7. Similarly, at a total of twenty, if one
index is at least nine use 5,6,9, giving

    .297 + .3254 + .3773 < 1.

All three indices must therefore be at most eight.

Now use M = .364, giving R < 2.17. The second row of §2
excludes three labels even at the tenth long option. The
total is at most 1 + 9·2 = 19, the final contradiction.
