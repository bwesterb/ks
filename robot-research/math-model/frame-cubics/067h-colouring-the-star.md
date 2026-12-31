# Colouring the three-leaf star by a logarithmic potential

Use the final case of [067g](067g-the-three-leaf-star.md).
Thus E is mean with positive weights p₀,p₁,p₂ of sum one,
A is fixed with |A| < 2 and

    H = {(f,t) in ℝ³ × ℝ : E f = 0},
    ⟨(f,t),(g,u)⟩ = E(fg) + t u.

**Theorem.** A single independent selection of real rays in H
meets every orthogonal triple (f,t),(g,u),(h,v) satisfying

    E(fgh) + A t u v = 0.                                        (1)

As in [067f](067f-colouring-the-cubic.md), the selection
comes from a closed curve whose points come in perpendicular
pairs. The main difference is the extra scalar coordinate.
It takes both signs and we need the two formulae to agree
where it vanishes.

## 1. The two gaps give the other two axes

Write

    P(s) = s² − A s + 1,      P(s,t) = s² − A st + t².

The first is strictly positive and the second is positive
definite. First use a ray (x,1) with x taking three distinct
values. In either of the two gaps between consecutive values
there is exactly one root d of

    E[P(x)/(d−x)] = 0,                                          (2)

since the function strictly decreases from positive infinity
to negative infinity. Long division and E x = 0 give

    E[1/(d−x)] = (d−A)/P(d).

Set

    y = A−d + P(d)/(d−x).

Then E y = 0 and

    xy + 1 = (A−d)x + d y,      E(xy) = −1.                     (3)

Hence (y,1) is perpendicular to (x,1). Its frame with (x,1)
has zero value in (1). Indeed for every (h,v) in H,

    E(xyh) + A v = (A−d)⟨(x,1),(h,v)⟩ + d⟨(y,1),(h,v)⟩.

This also makes (y,1) an eigenvector with eigenvalue d
of the symmetric form on (x,1)⊥. The two gap roots give
perpendicular eigenvectors with different eigenvalues.
Thus they give the unique unordered zero frame through (x,1).

For fixed d the formula for y is increasing on either side
of d and takes values above A−d on the left and below it on
the right. Thus the two gap choices give the two cyclic
shifts of the order of the three coordinate labels. For a
chosen label, say 0, **exactly two** axes have their extreme
at 0, meaning that the value there is largest or smallest.
These two axes are partners under the gap adjacent to that
extreme. One has label 0 highest and the other lowest.

## 2. A chart for both partners

Scale an eligible ray so that f₀ = 1. This is possible
because E f = 0 and the extreme is strict. Work in the
affine plane of all such representatives (f,t). Put

    m = max(f₁,f₂),       p = p₀,
    o = ((1,−p/(1−p),−p/(1−p)),0).

Our open domain is the strip m < 1 with the closed segment
{t = 0, m ≤ 0} removed. The segment contains o in its
relative interior. For t ≠ 0, use x = f/t. With d the root
in the gap adjacent to x₀, put b = td. Equivalently

    m < b < 1,       E[P(f,t)/(b−f)] = 0.                        (4)

There is still a unique simple root when f₁ = f₂, or
when t = 0 and m > 0. The polynomial weights at the two
ends of the gap are always positive on our domain. The
root b varies smoothly there.

For t ≠ 0 use (3) and normalize the partner to the chart,

    T(f,t) = (g,u) = (y/y₀, 1/y₀).

In particular u and t have opposite signs. The zeroth
entry of y is the extreme opposite to the one at x₀,
even if the other two values tie. The reverse gap root
is A−d, since x = d + P(d)/(A−d−y) by (3), and A−d
lies between y₀ and both other entries. Hence T is an
involution. In chart coordinates the formula is

    u = −t(1−b)/(b−At+t²),
    gᵢ = −(1−b) [t² + (b−At)fᵢ] / [(b−At+t²)(b−fᵢ)].           (5)

The denominator b−At+t² is positive. For t ≠ 0 this
follows from u and t having opposite signs. At t = 0
we have b > m > 0. Thus (5) extends smoothly at t = 0.

There gᵢ = −(1−b)fᵢ/(b−fᵢ), so g₀ = 1 and every other
gᵢ < 1−b. At least one of the other gᵢ is positive
since some fᵢ is negative. Thus the extension stays in
the domain. By continuity T is a smooth involution throughout
and every point is perpendicular to its partner.

## 3. The potential and its two constants

Let F₊ and F₋ be the two primitives on the real line with

    F′(d) = (d−A)/P(d),     F₊(d) − log|d| → 0 as d → +∞,
                              F₋(d) − log|d| → 0 as d → −∞.

These constants are well defined since F′(d)−1/d = −1/[d P(d)].
Differentiation followed by the limit at infinity gives

    F₊(d) + F₋(A−d) = log P(d).                                  (6)

For t ≠ 0 put

    Φ(f,t) = E log|d−x| − Fsign(t)(d),       x = f/t, d = b/t.

Then Φ(T(f,t)) = −Φ(f,t). Indeed t and u have opposite
signs, the gap root changes to A−d, and
|A−d−y| = P(d)/|d−x|. Use (6).

At t = 0 put Φ = E log|1−f/b|. This extension is smooth.
Near a point of the domain with t = 0 we have b > 0.
The difference Fsign(t)(b/t)−log|b/t| is the function
of z = t/b vanishing at zero with derivative

    z/(1−Az+z²).

This follows from the derivative and **both** normalizations
of the primitives. Thus the sign reversal extends to t = 0.

Write h = (f,t). For a variation (η,τ) tangent to the chart
the differential has a useful exact form,

    DΦ(h)[(η,τ)] = λ(h) ⟨(η,τ),T(h)⟩,
    λ(h) = (b−At+t²)/[(1−b) P(b,t)] > 0.                         (7)

Indeed for t ≠ 0 the derivative with respect to the gap
variable d is zero by (2). The derivative in a mean-zero
variation δx is −E(y δx)/P(d). Use δx = (η−τx)/t,
E(xy) = −1 and (5) to obtain (7), with the rest by continuity.

For any radial half-line h = o + r w in the chart,

    dΦ/dr = −λ(h) p/[(1−p)r] < 0,

since ⟨h,T(h)⟩ = 0 and ⟨o,T(h)⟩ = p/(1−p).

## 4. Limits and the closed curve

A convenient expression, with bounded remainder throughout
the domain, is

    Φ = E log|b−f| − (1/2) log P(b,t) + O(1).                    (8)

Indeed F₊ and F₋ each differ from (1/2) log P(d) by a
bounded amount, by their derivatives and behaviour at
infinity.

At the outer edges of the strip, m tends to one and b
tends to one with it. The zeroth logarithm then tends to
minus infinity. The other logarithms are bounded above
since E f = 0 and all fᵢ ≤ 1. At infinity in the strip
|t| tends to infinity and again Φ tends to minus infinity
by (8).

At the inner segment t = 0, m ≤ 0, we claim Φ tends to
plus infinity, including at the endpoints. First b tends
to zero. At a point on the segment the limiting sum in
(4) has value zero at b = 0, omitting zero terms, and is
strictly negative at every fixed small ε > 0. This forces
b < ε nearby. If the limiting m is zero, use b > m for
the lower limit. Otherwise a small negative argument of
that sum gives a strictly positive value and hence a lower
bound tending to zero.

Write ρ = √(b² + t²). From (4) by long division,

    Σ over i = 1,2 of pᵢ P(b,t)/(b−fᵢ)
       = b−At + p P(b,t)/(1−b) = O(ρ).

Both summands are positive and P(b,t) ≥ (1−|A|/2)ρ².
Hence b−fᵢ ≥ cρ for i = 1,2 with some c > 0. In (8)
write the logarithms as E log(|b−f|/ρ), again up to a
bounded remainder. The zeroth term tends to plus infinity,
and neither other term can tend to minus infinity.

Thus Γ = {Φ = 0} is a smooth closed radial graph around
o. Each half-line has a unique crossing by (7), with a
nonzero radial derivative. This includes the two directions
along the inner segment, starting at its endpoints.
The closed region K it bounds contains the whole inner
segment in its interior, and lies in the strip m < 1.
The involution T permutes Γ and interchanges the two sides
where defined.

## 5. Selection on the boundary and all zero frames

Apply [067f §4](067f-colouring-the-cubic.md) verbatim
to this curve. For clarity, (7) says the tangent at h
is perpendicular to T(h). For fixed k on Γ the function
⟨h,k⟩ on Γ has just two stationary points, since
T(h)−o must be parallel to k−o. The two radial directions
give value zero at h = T(k) and a positive value at the
other point, as ⟨h−o,T(h)−o⟩ is negative. Taking radial
segments from o proves that all mutual products in K are
positive except between boundary partners, where they vanish.

Select the interior of K and one ray from each boundary
pair, for instance the lexicographically first. Select
nothing else. This is independent on the entire projective
plane. For a frame in §1 the two eligible representatives
are partners under T. Either one lies inside, or they form
a boundary pair. In either case the frame has a selection.

Every other zero frame can be approximated by those of
§1. Indeed we are in the three-leaf star case, so at least
one ray of the frame is nonspecial. It has a unique unordered
completion with zero cubic by [067 §1](067-seven-independent-frames.md).
Approximate this ray by rays with nonzero scalar coordinate
and three distinct function values. Their zero completions
converge as unordered pairs by uniqueness and compactness.
If the limiting frame has no interior ray, pass to a subsequence
with the same slot represented in K. Its limit is on Γ, so
the partner slot, fixed on a further subsequence, converges
to the partner under T by continuity near Γ. The limiting
frame contains that boundary pair and is hit as well.
