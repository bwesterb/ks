# A Petersen set of special directions is a four-point probability space

Let C be a nonzero harmonic cubic with ten special directions,
as in [067d](067d-ten-special-rays.md). Special means that
C(x,y,z) vanishes on every orthogonal frame through x.
The perpendicularity graph of the special rays is then
the Petersen graph.

**Theorem.** There are four positive numbers p₀,p₁,p₂,p₃
summing to one. Write E for the weighted mean and identify
real Euclidean three-space isometrically with

    H = {f in ℝ⁴ : E f = 0},         ⟨f,g⟩ = E(fg).

Products of functions on the four points are pointwise.
In these coordinates the ten special rays are

    Aᵢ = 1ᵢ/pᵢ − 1,      Bᵢⱼ = 1ᵢ/pᵢ − 1ⱼ/pⱼ     (i < j),

where 1ᵢ is the indicator of point i. For every orthogonal
frame f,g,h the missing-cubic equation is just

    C(f,g,h) = 0   ⟺   E(fgh) = 0.                              (1)

The representation uses all ten special directions in space.
There is no need for them to be rays of the original KS problem.
[067f](067f-colouring-the-cubic.md) gives a colouring of **all**
frames satisfying (1), with the pair rule even across frames.

## 1. Find the four rays with negative pair products

Label the Petersen vertices by two-element subsets of five
symbols, with disjointness giving perpendicularity. Pick one
symbol. Its four incident vertices are mutually nonorthogonal.
Choose nonzero representatives x₁,…,x₄. For each pair, the
common normal of xᵢ,xⱼ is the vertex labelled by the two
remaining symbols. Opposite pairs give perpendicular normals.
The scalar product identity for cross products therefore gives

    (x₁·x₂)(x₃·x₄) = (x₁·x₃)(x₂·x₄) = (x₁·x₄)(x₂·x₃).             (2)

Rescale and sign the four vectors to have every off-diagonal
dot product equal to a common σ in {−1,1}. Indeed first
scale the last three to make their dot products with the first
equal to one. Their mutual products are now all equal by (2).
Use a common scale on the three to make the absolute product
one and then rescale the first accordingly.

Put dᵢ = xᵢ·xᵢ − σ. The Gram matrix is D + σJ for
D = diag(dᵢ) and J all ones. It is singular and every
two-by-two principal submatrix is positive definite.
No dᵢ vanishes. Otherwise the others are nonzero by the
two-by-two test and the determinant is σ times their product.
Thus the kernel equation gives

    Σ 1/dᵢ = −σ.

The kernel is one-dimensional and has all coordinates nonzero.
Any three of the rays are independent.

If σ = 1, exactly one dᵢ is negative. At least one is
negative by the sum and two would violate the two-by-two
test. Change the chosen symbol to the **other** symbol of
this ith vertex. The new four consist of xᵢ and the three
pair normals to the other three x's. Use their dual basis
as representatives of those normals. Its Gram matrix is

    D₀⁻¹ + dᵢ D₀⁻¹ J D₀⁻¹

by direct inversion, where D₀ omits entry i. Its off-diagonal
entries are negative. Thus the product of the three mutual
dot products is negative, a sign invariant under independent
rescaling. By (2) we can now normalize with σ = −1.

## 2. Construct the model

Index these four rays by 0,1,2,3. With σ = −1 all dᵢ are
positive and pᵢ = 1/dᵢ sum to one. Their Gram matrix is
exactly that of the Aᵢ above. Hence there is an isometry.
Since ⟨Aᵢ,f⟩ = fᵢ on H, the remaining six common normals
are exactly the Bᵢⱼ.

The trilinear form E(fgh) has zero pairing with every frame
through these ten directions. At Aᵢ the two other functions
both vanish at i and are orthogonal. At Bᵢⱼ the other
functions have equal values at i and j. Subtract the trace
part to make a harmonic cubic. This changes no value on an
orthogonal frame since a trace part is the symmetrization
of a linear form times the inner product.

This harmonic part is nonzero. Take f with four distinct
nonzero values in H. If the pairing vanished on every frame
through f, then for every nonzero g perpendicular to f in H
we would have

    fg = a f + b g.                                               (3)

Indeed 1,f,g and a completing h are an orthogonal basis of
ℝ⁴ and fg is perpendicular to 1 and h. Here a cannot be
zero, as otherwise g would have support at only one point.
Then (3) makes every coordinate of g nonzero. But we can
choose g with one prescribed zero in the plane H ∩ f⊥.

## 3. Uniqueness up to scale

Two harmonic cubics having these ten special directions must
be proportional. For a fixed one of the ten directions v take
the map from cubics to binary cubics on v⊥ of [067, equation
(1)](067-seven-independent-frames.md). The three neighbours of
v are roots, so the possible images lie in a space of dimension
one. Any linear combination with zero image is zonal about v by
the calculation there. A nonzero such zonal cubic cannot have
a special direction x distinct from v and nonorthogonal to v.
One can complete x to a frame all of whose axes are nonorthogonal
to v. Since such an x occurs among the ten, the map is injective
on the space in question. This proves (1).

In particular every four-point model with positive weights
also has exactly these ten special rays. Its harmonic part is
nonzero, and cannot be zonal by the same argument. Apply 067d.
