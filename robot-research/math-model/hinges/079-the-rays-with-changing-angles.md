# A smaller set of rays carrying all transcendence

Take a finite family X of distinct real rays in three-space. Assume
its perpendicularity graph is connected, stays connected after
deleting any one ray and has minimum degree at least two. Every
ray-critical KS system through 31 has these properties by
[051](../connectivity/051-cuts-and-types.md). The argument below
only uses the graph hypotheses.

Fix any subfield k of ℝ. Call a ray x a **hinge** if two neighbours
y,z of x have a squared cosine transcendental over k. In other
words, something transcendental occurs in the pencil of right
angles through x. Write H for this set, and use unit representatives.

**Theorem, by hand.** Suppose some squared cosine of X is
transcendental over k. Then

* H spans three-space, and removing any one member still leaves
  a spanning set. In particular there are at least four hinges.
* Over the real algebraic closure K of k inside ℝ, **the signed
  inner products on H recover the entire signed Gram matrix up to
  one square root**. In particular the squared cosines on H have
  the same transcendence degree over k as the whole table.
* There is a decomposition of X into sets with algebraic internal
  squared cosines over k. Two different sets share at most one ray.
  The rays in more than one set are exactly H. Each set contains
  at least two and at most half the hinges. The incidence graph
  between the sets and H has **girth at least eight**.

The construction uses angular velocities as in
[078b](../ramsey/078b-two-gram-matrices.md). It distinguishes
a changing angle **at** a ray from movement **of** that ray.
A hinge can be held fixed by rotating the whole system.

## 1. A derivative detecting precisely the transcendental elements

Adjoin to K the finitely many unit coordinates, obtaining L.
Choose a transcendence basis t₁,…,tᵣ over K. Choose real algebraic
numbers λᵢ linearly independent over ℚ, for instance the first r
powers starting at exponent zero of the positive root of Xʳ−2.
Define a derivation D by killing K and prescribing

    D tᵢ = λᵢ tᵢ.

This extends by the product and quotient rules and then by
implicit differentiation of separable minimal polynomials.

Its kernel on L is exactly K. On polynomials, distinct monomials
have distinct weights Σ mᵢ λᵢ. If P/Q in lowest terms is nonzero
and constant under D, then P divides DP and Q divides DQ. Since
D does not raise degree, P and Q are eigenvectors with the same
weight. They are proportional monomials. For a constant algebraic
over the rational functions, differentiate its monic minimal
polynomial. The polynomial of coefficient derivatives has smaller
degree and vanishes at the same element. It is zero, so the element
is algebraic over K and therefore belongs to K.

## 2. A point for each edge and a line for each hinge

For x ⊥ y there is a unique angular velocity p = pₓᵧ with

    Dx = p × x,         Dy = p × y.

Adjoin x × y for this calculation. The three columns are an
orthogonal matrix. Its derivative times the transpose is skew
and hence cross product by some p. Uniqueness follows already
from the two independent axes. In particular the three edges
of a basis have the same point p.

All the points at x lie on a line in direction x. Two such
points pₓᵧ and pₓ𝓏 differ precisely when the angle at x between
y and z changes. Indeed

    D(y·z) = (pₓᵧ − pₓ𝓏) · (y × z).

The difference is parallel to x, and y × z is a nonzero multiple
of x. A zero dot product has zero derivative, so the same test
works with squared cosines. Thus x is a hinge exactly when the
line contains at least two different points.

For each distinct velocity point p, put into its **block** all
endpoints of edges assigned to p. Every edge between members
of this block has velocity p by uniqueness. Its members have
algebraic internal dot products since D kills them. Any two
different blocks have at most one common ray, which is necessarily
a hinge. There are at least two blocks, since otherwise all
coordinates undergo one rotation and all squared cosines are
constant.

The incidence graph of blocks and hinges is connected and remains
connected after deleting one hinge. Indeed a path in the original
graph transfers to a walk through the blocks of its edges, switching
only at common hinges. After deleting a hinge one may still start or
end in each block since every block has at least two original rays.
In particular each block has at least two hinges. Otherwise removing
its sole hinge would disconnect it.

## 3. No triangle of blocks

Assume three distinct blocks meet pairwise at three distinct hinges
x,y,z. Their three velocity points form a triangle with sides
parallel to x,y,z. Hence x,y,z are coplanar. Each pair has constant
dot product since it occurs together in a block.

Take the block p containing x,y. The expression z = s x + t y
uses s,t in K by the two by two Gram system. Therefore
Dz = p × z too. The other two velocity points now equal p by
uniqueness on a pair of independent directions, a contradiction.

This proves the girth assertion, since two blocks cannot share two
rays. In particular, if a block contains h hinges, choose for each
one a different block through that hinge. Each chosen block has
another hinge outside the original block and these further hinges
are distinct. Thus |H| ≥ 2h.

## 4. The directions really span

The span of the differences of velocity points is exactly the
span of H, by connectivity and the lines in §2. Moreover every
hinge direction is in the span of the others. Join two different
points on its line along a walk avoiding that hinge and add the
successive differences.

Suppose this span is a plane W. Subtract the same p₀ from all
velocities, putting the remaining velocity points in W. For any
two hinges x,y the derivative D(x·y) is then zero, since
x × y is perpendicular to W. Thus all their pairwise dot products
belong to K. Choose two independent hinges x,y in a common block p.
Every other hinge is a linear combination of these two with
coefficients in K, as in §3. Hence p gives the derivative of
every hinge. Every block contains at least two of them, so every
velocity point is p, impossible. A line cannot contain two
different ray directions. This proves spanning and the assertion
after deleting any one hinge.

One consequence is that even the **angular velocities of the edges**
must affinely span three-space. The proof uses the product rule on
actual coordinate relations, including coplanarity. It does not
assert that every formal first-order solution at a singular position
has this property.

## 5. Reconstruction

Let E be K with the signed Gram entries of H adjoined. Take a basis
of three hinges and write δ for the determinant of their unit
columns. The metric in this basis is over E, δ² belongs to E and
all other hinges have coordinates over E by their scalar products
with the basis.

For an arbitrary ray z choose its block p and two hinges u,v in
that block. Both u·z and v·z belong to K. So does det(u,v,z),
since the three columns have derivatives given by one rotation,
which has trace zero. These three quantities determine z linearly.
In our hinge basis the third equation uses δ times the determinant
of the coordinate columns. Thus every unit vector, and hence the
entire signed table, is over E(δ). If some block has three
independent hinges one can choose δ in K.

This result also works relative to a field k generated by selected
measurements. It controls what transcendence remains after those
measurements. It gives no bound on the algebraic degree of K over k.

## 6. Other derivations

Sections 2 to 5 apply to any derivation of a subfield of ℝ
containing the coordinates, taking values in that same subfield,
which changes at least one Gram entry. Take its kernel as the
field of constants and call x a hinge when some y·z in its link
has nonzero derivative. A square has zero derivative exactly
when its argument does, and every element algebraic over the
kernel is in the kernel. Section 1 serves to arrange this test
simultaneously for all transcendental angles over a specified k.
