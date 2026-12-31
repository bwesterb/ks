# Three contacts between two fixed pieces

**Theorem.** Two labelled groups of real rays in three dimensions
have fixed internal shapes. Suppose three specified right angles
join them, using three distinct rays of each group. There are
**at most eight relative rotations** for which all labels remain
distinct. Eight is sharp.

This applies at every order, without uncolourability. A related
bound on the number of placements of a single base is given below.
At an isolated solution the derivatives of the constraints may
still be dependent.

## 1. Coordinates

Take unit vectors for the three marked rays of each piece. The
constraints are

    aᵢ · R bᵢ = 0,     i = 1,2,3,       R in SO(3).

If a₁ ⟂ a₂ and b₁ ⟂ b₂ this makes a four-cycle. There is no
distinct placement in that case, since two rays have just one
common perpendicular. Otherwise, in separate coordinate systems
and with suitable signs, take

    a₁ = b₁ = e₃,
    a₂ = (sin α, 0, cos α),     b₂ = (sin β, 0, cos β),
    A = cot α ≥ B = cot β ≥ 0,     A > 0.

Here 0 < α,β ≤ π/2 and we may exchange the pieces. Let the third
rays have colatitudes with cotangents C,D and azimuths φ,ψ,
respectively. None of the four colatitudes has zero sine.

The first contact says that x = R e₃ and y = Rᵀ e₃ are equatorial
unit vectors. Write their azimuths as t and s. They determine R,
since R takes e₃,y,e₃ × y to x,e₃,x × e₃. Dividing by the products
of the sines of the colatitudes gives the remaining two equations

    f = A cos s + B cos t − sin t sin s = 0,
    g = C cos(s−ψ) + D cos(t−φ) − sin(t−φ) sin(s−ψ) = 0.

The parametrization also works with complex entries satisfying
the same bilinear equations. For the count over the complex
numbers, a pair (cos t, sin t) means any (c,u) with c²+u² = 1,
parametrized by the nonzero number z = c + iu, with z⁻¹ = c − iu.

## 2. Unequal angles

Suppose A > B. For fixed t these are two linear equations for
the coordinates of y. Write u = sin t, c = cos t, v = sin(t−φ).
The coefficient determinant is

    H = A(C sin ψ − v cos ψ) + u(C cos ψ + v sin ψ).

It is not identically zero. The only second harmonic is from
uv sin ψ, so an identity requires sin ψ = 0. Next C u = A v
forces sin φ = 0 and C = A cos φ, making a₃ the same ray as a₂.

Let N,M be the Cramer numerators. Every solution satisfies

    N² + M² − H² = 0.

This is a trigonometric polynomial of order at most four. It
cannot vanish identically, since then N/H, M/H would solve the
unit circle and the first linear equation over the rational
function field in z. Taking the square of the coordinate
perpendicular to the row (A,−u), with the same scaling, gives

    (u cos s + A sin s)² = A² + 1 − (1+B²)c².

The right side has simple zeros. The two values of c at a zero
are distinct and neither is ±1, so each gives two simple roots
under c = (z+z⁻¹)/2. A rational square cannot have a simple zero.

Multiplying the trigonometric polynomial by z⁴ now gives at most
eight roots with multiplicity. For H ≠ 0, y is unique. At a root
with H = 0 admitting a solution, N and M vanish too, so we have
at least a double root. The first equation still cuts the circle
in at most two points since A > 0. Thus the same eight bounds
the count of rotations.

## 3. Equal angles

For A = B > 0 take p = tan(t/2), q = tan(s/2) on projective
lines, using

    (cos t, sin t) = ((1−p²)/(1+p²), 2p/(1+p²))

and likewise for s. The first equation becomes

    A(1−p²q²) = 2pq.

Its two components are q = ρ/p, for the two real nonzero roots
of A(1−ρ²) = 2ρ. Both components include the points (0,∞) and
(∞,0). On each one g has numerator of degree at most four in p
after multiplying by (1+p²)(p²+ρ²), counted homogeneously.

If one numerator vanished identically, evaluating g at the
two common points would give

    sin φ sin ψ = 0,      C cos ψ = D cos φ.

By symmetry suppose sin φ = 0. The odd part of the numerator
is then

    2p sin ψ [ Cρ(1+p²) + cos φ (p²−ρ²) ].

The bracket cannot vanish identically since 1+ρ² > 0. Hence
sin ψ = 0 as well. Using f, the identity for g reduces to

    (C cos ψ − A cos φ cos ψ)(cos s + cos t) = 0.

Here cos s + cos t is not identically zero, for example at p = 1
since ρ² ≠ 1. Thus C = A cos φ, again duplicating a₂. We have
at most four roots on each component, as required.

## 4. Sharpness

Take identical ordered unit triples on both sides with all three
off-diagonal inner products 1/10. Their Gram matrix G has
eigenvalues 6/5, 9/10, 9/10. For each of the four sign patterns
σ in {±1}³ up to global reversal, take the axis n with

    aᵢ · n = k σᵢ,     k² = 1/(σᵀ G⁻¹ σ) ≤ (6/5)/3 < 1/2.

There is such a unit axis by invertibility. The two rotations
about it with cos θ = −k²/(1−k²) give the three required zeros,
by the formula aᵢ · R aᵢ = k² + (1−k²) cos θ. These eight
rotations are distinct. No image can duplicate a ray on the
other side, since no two rays of the original triple are
perpendicular and R aᵢ is perpendicular to aᵢ.

## 5. Consequences

* **Three contacts suffice unless all have a common endpoint.**
  For disjoint pieces, if a occurs twice it is fixed as the
  common perpendicular of two rays of the other piece. There
  are two signs for this axis. For each, the third contact with
  a different endpoint gives at most two rotations around the
  axis. In fact the dot product is a constant plus a first
  harmonic with nonzero amplitude, as neither endpoint is on
  the axis. This gives at most four rotations. If two pieces
  already share one ray, the same argument needs just one
  contact avoiding that ray. Sharing two rays suffices by itself.
* **A loose base.** A base with three different outside blockers,
  one per axis, has at most **two placements as labelled rays**
  relative to the blockers. The eight rotations come in groups
  of four by the even sign changes of a frame. In particular
  this holds at every three-edge cut isolating a base in
  [054c](../small-cuts/054c-three-and-four-edge-cuts.md).
* **Fields.** Suppose each piece is given in its own projective
  coordinates over a real field K with positive definite metric
  over K. In the three distinct contact case, the relative
  projective map is defined over an extension of K of degree
  **at most eight**. Indeed, the passage to the coordinates of
  §1 is algebraic, using square roots. The proofs of §§2–3 give
  only algebraic solutions over those coefficients. Each
  K-conjugate of a relative projective map still matches the
  two metrics up to a nonzero scalar and satisfies the contacts.
  In the fixed coordinates of §1 each such complex projective
  map has a unique orthogonal representative of determinant one,
  by rescaling and choosing the sign. Thus the count over the
  complex numbers bounds the degree of the field of entry ratios.
* **Motion.** Take any continuous motion preserving prescribed
  right angles with distinct rays throughout. If two pieces
  each keep their internal shape, the hypotheses above imply
  their union does too, since its possible shapes are finite.
  One may repeatedly merge such pieces. A repeated endpoint
  alone does not pin the rotation about that endpoint.

These implications test rigidity of a union once rigidity of
the pieces is known. A flexible graph might have no such
decomposition.
