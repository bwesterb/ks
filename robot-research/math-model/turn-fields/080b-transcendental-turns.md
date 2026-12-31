# Counting turn angles transcendental even over ℚ(π)

Use the frames, rings, pivots, turns and D of
[080](080-integral-turns-in-every-ring.md). Angles in this
note are measured in radians. All rays are real.

**Result using an external theorem.** Every ring has **two
nonconsecutive turns θ each transcendental over ℚ(π)**.
Every KS family has at least **2T + E − n + 3** such turns,
and at least one original basis contains two different
pivots with such turns. The 25–27 comparison bounds of
[080c](080c-leaves-of-three-trees.md) therefore apply
also to this stronger test.

This means each indicated θ and π are algebraically independent.
The different θ need not be independent of one another, or
even different as real numbers. These are counts of distinct
frame comparisons. For example, transcendence of θ says nothing
by itself about transcendence of cos² θ.

The input is the complex Schanuel inequality as stated in
[OpenAI, Schanuel's conjecture, Theorem 1](https://github.com/openai/math/blob/main/preprints/Schanuels-conjecture-December-11-2026/paper.pdf),
a consequence there of **arithmetic tensor geometry**. See
[family 382 and its formalization scope](https://github.com/openai/math/blob/main/lean/docs/382.md)
and [the exact assertion](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/Schanuel.lean#L40-L41).
I use the result as an external input. I have not independently
verified that proof or built its Lean development. The arguments
in 080, and the valuation statement of §2 here, are independent
of that input.

## 1. Put all the easy turns outside the valuation ring at once

List all turns algebraic over ℚ(π). Choose from them angles
a₁,…,aₛ forming a rational basis of their span modulo ℚπ.
Thus iπ, ia₁,…,iaₛ are rationally independent. The external
inequality says that the tuple of these numbers together with
their exponentials has transcendence degree at least s+1.
The arguments together have degree of transcendence one, and
exp(iπ) = −1. Consequently

    zⱼ = exp(iaⱼ),     1 ≤ j ≤ s,

are algebraically independent, even over ℚ(π).

Choose a valuation above 2 with v(zⱼ) = wⱼ v(2) for integers
wⱼ to be chosen. On the rational function field in the zⱼ
use the usual minimum-coefficient valuation in variables
zⱼ / 2^wⱼ. Multiplicativity follows by reducing polynomials
with integral coefficients and at least one unit coefficient.
Extend to the complex numbers, then restrict as needed. For
existence one can use the dominating valuation ring of
[Stacks 10.50.2](https://stacks.math.columbia.edu/tag/00IA)
applied with the larger ambient field, as in 069 §1.

Every listed θ satisfies an equation

    N θ = m₀ π + Σ mⱼ aⱼ

with integers and N positive. Choose the integer vector w
avoiding the finitely many hyperplanes Σ mⱼ wⱼ = 0 for
the nonzero coefficient vectors. For example take consecutive
powers of a sufficiently large integer. Then v(exp(iθ)) ≠ 0
for each listed angle outside ℚπ. An integral turn would have
both exp(iθ) and exp(−iθ) integral, which is impossible.
The remaining listed turns are nonintegral by 080 §4.

Thus **one valuation** makes all the listed turns nonintegral.
Apply 080 to this valuation. This proves the result including
the two separate pivots on one basis.

## 2. A restriction on the angle field without Schanuel

Let r be the dimension over ℚ of the span of **all** the
turns modulo ℚπ. Let d be the transcendence degree of their
squared cosines over ℚ. Then

    d ≤ r,      d ≤ r−1 if there is any ring.                  (1)

More precisely, there is a rational subspace of dimension
at most r−d in the span modulo ℚπ which contains **nonzero
classes** of turns with all the incidence conclusions of 080.

Indeed take a transcendence basis from the phases exp(iθ).
It has d members since the phase and the squared cosine are
algebraic over one another. The angles so chosen are rationally
independent modulo π. Choose a valuation with values on these
phases rationally independent, extending the place at 2.
In the preceding construction take positive real weights
linearly independent together with 1 over ℚ. The minimum
weighted valuation on polynomials has a unique lowest monomial,
so is multiplicative. Extend the valuation to the complex
numbers. Equivalently one can use independent coordinates in
a lexicographically ordered value group.

Now [θ] ↦ v(exp(iθ)) is a rational-linear map on the span
modulo π with image of dimension at least d. Here the value
group of an algebraically closed field is divisible. All
integral turns have nonzero class by 080 §4 and belong to the
kernel. This proves the assertion. If r−d = 1, all these
necessary comparisons are rational multiples of a **single**
turn modulo π.

For a connected family the value of d is also that of the
**whole squared-cosine table**. Starting from one frame,
products of transition matrices recover every vector in
that frame, using only algebraic extensions for signs and
square roots. Conversely every turn is computed up to a
quarter-turn and sign from two real neighbours of its pivot.

## 3. What to measure

If a is the transcendence degree of the radian turns over
ℚ(π), the same external inequality gives

    a ≥ r − d.

In particular for a rigid placement with algebraic squared
cosines, a = r. In that case rationally independent angles
modulo π are algebraically independent over ℚ(π). The
interesting part of §1 is that it also works for arbitrary
transcendental placements. One need never assume rigidity.
