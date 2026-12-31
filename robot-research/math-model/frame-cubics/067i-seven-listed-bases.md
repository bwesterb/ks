# Seven independent listed bases in every real KS system

**Theorem, by hand.** In dimension three let ℬ be any family of
required real orthogonal triples. Impose at most one selection
per perpendicular pair and exactly one per required triple.
If the system is uncolourable there are **seven triples of ℬ**
whose harmonic cubic polynomials

    P_B(t) = (a·t)(b·t)(c·t),     B = {a,b,c},

are linearly independent. There is no assumption of criticality,
coverage by bases, or inclusion of all possible triples.

More strongly, **for every nonzero harmonic cubic C there is
one independent selection on the whole real projective plane
meeting every frame with C(a,b,c) = 0**. Here C denotes the
symmetric trilinear form of the cubic. The selected rays even
admit simultaneous signs giving pairwise positive dot products.

## 1. Proof and reading order

The harmonic cubics have dimension seven. In the coefficient
tensor inner product, ⟨C,P_B⟩ = C(a,b,c), by symmetrisation
as in [067 §1](067-seven-independent-frames.md). Thus failure
of the rank bound gives a common nonzero C orthogonal to all
the listed polynomials. Call the frames with zero pairing its
zero frames.

For a fixed C call a direction special if **every frame through
it** is a zero frame. Equivalently the restriction of C(x,−,−)
to x⊥ is scalar. The classification and proof have four cases.

* [067g §§1–3](067g-the-three-leaf-star.md) gives existence
  of a special ray, the zonal and special-triangle cases, and
  the two remaining possibilities. In the first two cases a
  circular cap and an octant respectively give the selections.
* [067d §§1–2](067d-ten-special-rays.md) gives the closure
  and small graph argument used in that classification. For
  nonzonal C one may start directly with the binary cubic of
  [067 §1](067-seven-independent-frames.md). Its nonvanishing
  at the level of polynomials is automatic since C is nonzonal.
* When the graph is Petersen, [067e](067e-four-weights.md)
  realises the equation as a mixed third moment on four
  weighted points. [067f](067f-colouring-the-cubic.md)
  selects the inside of a closed curve together with one
  member of each perpendicular pair on it.
* For the three-leaf star, [067g §4](067g-the-three-leaf-star.md)
  gives a mixed third moment on three points with one extra
  scalar coordinate. [067h](067h-colouring-the-star.md)
  constructs the corresponding curve and proves the selection
  rule for all zero frames.

The two curved regions use the same geometric idea. At a
boundary point the normal to the cone is the perpendicular
partner assigned by the cubic. Every partner occurs once.
This makes scalar products nonnegative on the region and
the boundary pairs account for every zero. In the cap case
sign towards the pole and in the octant case use nonnegative
representatives. The chosen representatives have strictly
positive mutual products in all four cases.

This proves the stronger assertion. Applying it to a missing
cubic would give a colouring of ℬ, proving the rank bound.

## 2. A test and its limitations for enumeration

Order the three slots in each listed basis. Given its squared
cosines, form

    K(B,D) = det [ (bᵢ·dⱼ)² ]ᵢⱼ.

By [067 §3](067-seven-independent-frames.md) this is the
Gram matrix of the normalized, oriented frame polynomials.
It is positive semidefinite and has rank exactly seven in
every uncolourable family. Hence some **listed** seven-by-seven
principal determinant is strictly positive. Its square class
is that of 15 in the field of squared cosines by
[067c](067c-a-square-class-and-peres.md).

For a ray-critical KS system this also lets us choose the
seven reference frames of [067b](067b-the-field-from-determinants.md)
from the listed bases. The **columns** in that reconstruction
can still include completions of extra pairs. The theorem here
does not remove that requirement.

An exact symbolic rank loss, valid for every realisation of a
pattern, discards that pattern. A nearly singular numerical
matrix does not certify anything. Ordinary structure enumeration
has no squared-cosine table at the start, and many easy colourable
families have full rank too. This is a geometric necessity with
no measured runtime saving. In particular it supplies no lower
bound of 31 rays by itself.

## 3. A consequence for coherent selections

Let a selection be coherent if it admits the joint positive
signs above. For any finite list of frames and any proper
linear subspace W of the harmonic cubics, all frames whose
polynomials belong to W have a **common coherent transversal**,
even when all perpendicular pairs between frames are forbidden.
Choose any nonzero C orthogonal to W. This also applies to an
arbitrary union of dependent blocks whose joint rank is at
most six.

In particular among any six real frames there are choices
of one axis per frame and signs making every two distinct
choices have positive dot product. The conclusion persists
after adjoining every frame in their linear span.
