# Counting perpendicular pairs by layers of weight

Take distinct real rays in dimension three with nonnegative
integer weights. Independence means pairwise nonorthogonality.
No coverage hypothesis is needed.

**Theorem, by hand.**

* At total weight **27** some independent set has weight
  **at least nine**.
* At total weight **30** and with at most **28 positive
  weights**, some independent set has weight **at least ten**.

The first assertion only needs the elementary fact that two
distinct rays have at most one common perpendicular. The second
also uses the hand incidence inequality of
[104d](../projective-incidences/104d-seventy-five-on-thirty.md).
An intermediate consequence is **at most 68 perpendicular
pairs on 28 rays**, one below the uncorrected bound there.

**Three-mark repair.** Take any ten required bases and mark
at most three slots, marking all occurrences of each marked
ray. An independent selection avoiding the marks meets at
least **nine** of the ten. For **eleven** required bases the
same result, meeting at least **ten**, holds whenever the
available rays number at most 28 or there are fewer than
three marks. This allows unlisted geometric bases.

In particular on at most thirty real rays **any nonempty
independent selection missing ten or eleven required bases**
extends to meet all but at most one if it marks at most
three slots there. Mark the rays perpendicular to the
selection. In the case of eleven missed bases and three marks
at least one choice and one marked ray are absent from the
available support.

## 1. From circles to layers

Write W for total weight and α for maximum independent weight.
Remove zero weights. For each ray x put

    nₓ = Σ_{y ⊥ x} min(wₓ,wᵧ),       m = (Σₓ nₓ)/2.

Use the functions

    f(t) = (2/π) asin(sin(t/2)/√2),
    p(d) = 1 − d f(π/d)   for d ≥ 1,
    p(d) = 1 − d/2        for 0 ≤ d ≤ 1.

Here convexity and monotonicity refer to p. They follow
from concavity of f on [0,π], f(0) = 0 and matching slopes
at d = 1. The weighted-circle inequality of
[077f §§1–2](../independence/077f-counting-bases-on-one-circle.md)
and two uses of Jensen give

    α ≥ Σₓ wₓ p(nₓ/wₓ) ≥ W p(2m/W).                        (1)

Briefly, order rays by absolute inner product with a uniform
pole. When a ray outweighs its stronger neighbours together,
select it and evict its already selected neighbours. The gain
is at least the positive part of the difference. On x⊥ each
neighbour contributes min(wₓ,wᵧ) entries to the circle. When
there are at least wₓ entries, the expected deduction from
wₓ is the sum of f over the gaps from each entry to the one
wₓ places forward. Those gaps sum to wₓπ. Otherwise the
expected deduction is nₓ/2. This gives the first inequality.

For each positive integer j take Xⱼ to be the rays of weight
at least j. Then

    Σⱼ |Xⱼ| = W,         m = Σⱼ e(Xⱼ),                        (2)

where e counts unordered perpendicular pairs. In particular
**the layers can be grouped**. If several layers together
have a positions, their pair sum is at most M(a), the maximum
on a distinct rays. Apply independent generic rotations to
make the copies disjoint, preserving every pair within a
layer.

## 2. Weight twenty-seven

For n rays with degrees dₓ and average degree d we have

    n d(d−1) ≤ Σₓ dₓ(dₓ−1) ≤ n(n−1),

by counting nonreturning walks of length two. Thus d ≤ 6
through n = 31. Applying this bound on every layer in (2)
gives 2m ≤ 6W, so (1) gives **α ≥ W p(6)** on any support
of at most 31 rays. At W = 27 the support bound is automatic
and p(6) > 8/27, proving the first assertion by integrality.

## 3. Weight thirty

By 104d we have M(a) ≤ F(a) for a ≥ 4, with

    F(a) = (11a²+529a−250)/336.

In particular M(26) ≤ 62 and M(27) ≤ 65. At 28 rays and
69 pairs, deleting a vertex of degree at most two would
leave at least 67 pairs on 27 rays, impossible. With minimum
degree three the correction in 104d is nonnegative and
includes at least 12 for each vertex of degree four or less.
There is such a vertex since 138 < 5·28. But the slack
in the bound is just 23186−336·69 = 2. Hence M(28) ≤ 68.

If the support has at most 26 rays, split the layers into
two groups of sizes a and 30−a with both sizes between four
and 26 inclusive. Take the first layer if it already has
at least four rays. Otherwise accumulate up to the first
time the size reaches four. Convexity of F now gives

    m ≤ F(a)+F(30−a) ≤ F(4)+F(26) < 69.

At support size 27 use M(27)+M(3) ≤ 65+3 = 68. In either
case p(68/15) > 3/10, so (1) gives α > 9.

At support size 28 we have m ≤ 68+1 = 69. Only the case
m = 69 remains. There are two rays of weight two, adjacent
to each other, and 26 of weight one. Thus nₓ/wₓ is integral
except possibly at the two doubled rays, where it is a
multiple of 1/2.

Use the line L through (4,p(4)) and (5,p(5)). By convexity
p ≥ L outside (4,5). At the only possible interior value
9/2, L(9/2) < 0.30065 and p(9/2) > 0.30000. Thus

    α ≥ 30 L(138/30) − 4·0.00065
      > 12·0.30215 + 18·0.29875 − 4·0.00065
      = 9.00070.

This proves the second assertion.

## 4. Numerical inequalities by hand

For p(d) > 1−c put u = π/(2d). It suffices to check

    sin(cu) > sin(u)/√2.

Use 3.14159 < π < 3.14160, 0.707106 < 1/√2 < 0.707107.
With a,b denoting the latter two bounds and l,h the bounds
on u, Taylor's alternating inequalities put the difference
of the sines above, divided by u, between

    c−b + (a−c³)l²/6 − b h⁴/120
    c−a + (b−c³)h²/6 + c⁵ h⁴/120.

The fractions in the following table use those expressions
multiplied by a million. Entries are weakened outwards.

| d | c | Lower bound | Upper bound |
|---:|---:|---:|---:|
| 6 | 19/27 | 665 | |
| 68/15 | 0.7 | 93 | |
| 4 | 0.69785 | 42 | |
| 5 | 0.70125 | 44 | |
| 9/2 | 0.7 | 199 | |
| 4 | 0.6976 | | −24 |
| 5 | 0.7011 | | −29 |

## 5. Counting missed bases

Give each available ray weight its number of occurrences in
the missed bases. Since rays in a basis are pairwise
perpendicular, the weight of an independent selection is
exactly the number of these bases it hits.

For ten bases the available weight is at least 27, so use
§2 after reducing weights to sum 27 if needed. For eleven
it is at least 30. At equality use §3 under the support
hypothesis. At weight 31 or more the ordinary open cap
|x·p| > 1/√2 already has expected weight at least
31(1−1/√2) > 9 for a uniform pole p. This gives the stated
repair claims.
