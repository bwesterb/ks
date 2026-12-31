# The remaining cubics and a three-point normal form

Let C be a nonzero real harmonic cubic in dimension three,
viewed as a symmetric trilinear form. Call a frame x,y,z
a zero frame when C(x,y,z) = 0. Call x special when every
frame through it is a zero frame. We work with real rays.
A colouring is an independent selection hitting all zero
frames. Perpendicularity is forbidden across frames as well.

**Theorem.** Exactly one of the following holds for the
perpendicularity graph of the special rays.

1. C is zonal. All zero frames are colourable.
2. There is a triangle of special rays but C is nonzonal.
   All zero frames are colourable by an octant rule.
3. The graph is the Petersen graph. All zero frames are
   colourable by [067e](067e-four-weights.md) and
   [067f](067f-colouring-the-cubic.md).
4. The graph is a three-leaf star. In suitable coordinates
   the zero-frame problem has the following form. Use three
   positive weights p₀,p₁,p₂ of sum one, with E denoting
   weighted mean. Put

       H = {(f,t) in ℝ³ × ℝ : E f = 0},
       ⟨(f,t),(g,u)⟩ = E(fg) + t u.

   For a fixed number A with |A| < 2 the zero frames are
   the orthogonal triples satisfying

       E(fgh) + A t u v = 0.                                    (1)

The last case is coloured in [067h](067h-colouring-the-star.md).
In particular the pentagon, smaller stars and empty graph
left possible by [067d](067d-ten-special-rays.md) do not occur.

## 1. There is a special ray

Here is a short winding argument. With e = (0,0,1),
r = (cos θ,sin θ,0), a = (−sin θ,cos θ,0) use

    x = sin φ r + cos φ e,     b = −cos φ r + sin φ e

for 0 ≤ φ ≤ π/2. For each φ take the closed complex-valued
curve in θ

    C(x,a,a) − C(x,b,b) + 2i C(x,a,b).

A zero is exactly a special x since a,b are orthonormal in
its perpendicular plane. If there are no zeros, the winding
number about zero is constant in φ by continuous deformation.
At the north pole φ = 0 the frame a,b turns once in a
fixed plane. The displayed value winds twice in absolute
value since it equals C(x,a+ib,a+ib). At the equator the
change θ ↦ θ+π negates x and a and fixes b. The second
half of the value curve is therefore minus the conjugate
of the first half, giving winding zero. This is impossible.

## 2. A special triangle gives a colouring

If C is zonal, take its axis. Every zero frame has a member
perpendicular to that axis by [067](067-seven-independent-frames.md).
Select by the 45-degree cap about the axis and split ties
as in 067 §2. This works even on all zero frames at once.

Otherwise, given a special triangle, take it as the coordinate
axes. By 067d §3 the zero-frame equation reduces to

    Σ cᵢ fᵢ gᵢ hᵢ = 0.

Change axis signs so that cᵢ ≥ 0. At least two coefficients
are positive, since one alone is zonal.

**Select all nonnegative rays having first coordinate
strictly positive.** Here nonnegative means admitting a
representative with all three coordinates nonnegative.
All selected representatives have positive mutual products.

If a frame has no zero entries, its three axes are in three
different projective octants. Otherwise two could be made to
have the same signs, contrary to perpendicularity. If none
is in the positive octant, sign them so that each has one
negative coordinate. The negatives lie in different rows,
so all three products in the equation are negative. Thus
every zero frame of this kind contains a selected ray.

Every frame containing a coordinate axis also has a selection.
For the first axis this is immediate. For another axis the
complementary coordinate plane contains the first axis,
and one member of the planar orthogonal pair is nonnegative
with first coordinate positive.

Finally suppose a frame has a zero entry but no axis. For
this calculation permute coordinates to write its unit rays as

    (a,b,0),   (−b u,a u,v),   (b v,−a v,u)

with abuv nonzero. Its equation becomes

    −abuv(c₁ b + c₂ a) = 0.

Since at most one coefficient is zero, a and b must have
opposite signs. Of the last two vectors, exactly one can
be signed to have all entries positive. This property is
independent of the temporary permutation.

## 3. No special vertex of degree two

From now on there is no special triangle and C is nonzonal.
We can add the Euclidean quadratic form times a linear form
without changing any frame value. In cubic notation write
≡ for equality after such a change.

At any special x, use X for the x-coordinate and V = x⊥.
The X-linear part of C is X times a scalar quadratic on V,
so it can be absorbed into the X³ coefficient. Replace X²
in the part quadratic in X by minus the planar norm squared.
Thus

    C ≡ α X³ + F on ℝx ⊕ V,

where F is a binary cubic. For a unit ray y in V with in-plane
perpendicular z, the off-diagonal entry C(y,x,z) is already
zero. Comparing the remaining diagonal entries shows that y
is special exactly when F(y,z,z) = 0. This is an odd cubic
equation in y on rotating z with y. Thus x has at least one
special neighbour.

Choose such a y and use X,Y,Z as coordinates. We now have

    C ≡ α X³ + β Y³ + 3c Y²Z + d Z³.                            (2)

Here c ≠ 0, since c = 0 makes z special too. In x⊥ take
the ray s y + t z. Its special equation is

    t [(d−2c)s² + β st + c t²] = 0.                            (3)

Indeed evaluate F on (s,t),(−t,s),(−t,s). In y⊥ the ray
s x + t z instead has equation

    t [(d−c)s² + α st − c t²] = 0.                             (4)

For (4), compare the value on two copies of −t x + s z
with that on two copies of y times s²+t².

A multiple root at y in (3) would give d = 2c. Then the
quadratic in (4) has two different real roots with slopes
of product −1. These give perpendicular special rays in y⊥,
a special triangle. The same argument applies to a repeated
root anywhere, by choosing it as y. Thus each special vertex
has degree one or three.

Moreover the products of the two slopes of the quadratics
in (3) and (4) sum to −1, since they are (d−2c)/c and
(c−d)/c. At least one is negative. So at least one endpoint
of any edge has degree three. The triangle-free classification
of 067d §2 now leaves just the Petersen graph and the
three-leaf star.

## 4. A product on a three-dimensional space

In the star case take x to be its centre and y any leaf.
The quadratic in (4) has no real roots. Hence

    α² < 4c(c−d).

Divide (2) by the positive square root of c(c−d), reusing
the letters for the scaled coefficients. Now c(c−d) = 1
and |α| < 2. Set A = α.

We will realise the binary cubic F as a third moment on
three points. Adjoin a unit vector 1 perpendicular to V,
in a new Euclidean space ℝ1 ⊕ V. Define a commutative
bilinear product with 1 as identity and

    u * v = ⟨u,v⟩ 1 + F(u,v,−)♯,       u,v in V.

The sharp sign means the planar vector representing the
linear functional by the inner product. In the orthonormal
basis 1,y,z the matrices of multiplication by y and z are

    [ 0  1  0 ]       [ 0  0  1 ]
    [ 1  β  c ]       [ 0  c  0 ]
    [ 0  c  0 ]       [ 1  0  d ].

They commute because c² = 1+cd. Thus all multiplication
operators admit a common orthonormal eigenbasis e₀,e₁,e₂
by symmetry. For i ≠ j, eᵢ * eⱼ lies in both eigenlines,
so it vanishes. Write 1 = Σ qᵢ eᵢ. Then

    qᵢ(eᵢ * eᵢ) = eᵢ,

so every qᵢ is nonzero. Put pᵢ = qᵢ² and represent
Σ aᵢ eᵢ by the function fᵢ = aᵢ/qᵢ. Now 1 is the constant
one function, the product is pointwise multiplication and
the inner product is weighted mean of the product. Thus
V is exactly the mean-zero plane and F(u,v,w) = E(fgh).
Restoring x as the independent scalar coordinate t gives
(1) on orthogonal triples, as claimed.
