# A Ramsey test for algebraicity of all the squared cosines

Fix a **particular** placement X of a ray-critical uncolourable
system of at most 31 real rays in dimension three. Impose every
geometric basis and every perpendicular pair. Let F be the field
generated over ℚ by the squared cosines of all pairs of rays.

For each ray x in just one basis, choose one perpendicular
neighbour y outside that basis. Add the common perpendicular of
x and y. Do this once for the original rays only. A single added
direction may serve several choices. Take **both unit vectors** on
each original and added ray. Call the resulting point set Y.

A finite point set is *Euclidean Ramsey* if, for every finite
number of colours, in some sufficiently high Euclidean dimension
every colouring contains a monochromatic congruent copy of the
set. The scale is fixed. Colourings here are completely arbitrary.

**Theorem.** The following conditions are equivalent.

1. F is algebraic over ℚ.
2. Y is Euclidean Ramsey.
3. Every subset of Y of size at most **sixteen** is Euclidean Ramsey.

If F has a transcendental element, there is a witness on at most
sixteen points using at most **ten directions**. Even the whole
set Y admits an obstruction with a fixed finite number of colours,
uniform in the ambient dimension. If each ray already belongs to two
bases, the original signed vectors suffice.

This uses [OpenAI math, family 172](https://github.com/openai/math/blob/main/lean/docs/172.md)
for the implication from algebraicity to Ramsey. The other direction
uses the rank theorem [072b](../rigid-pieces/072b-six-derivative-directions.md).
We give its new part first. It uses the elementary derivative and
colouring ideas in §§2 and 7 of the
[Ramsey paper](https://github.com/openai/math/blob/main/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026/paper.pdf).
The two uses of the word colouring are different. Our original KS
constraint concerns just the rays of X. The Ramsey test involves
arbitrary colours on all points of a Euclidean space.

**Limit.** The result does not settle whether all smallest placements
have algebraic squared cosines. An algebraic placement can also be a
point on a moving family. Each graph admitting a real placement has
some algebraic placement by real closed field transfer.

## 1. What the tensor calculation measures

Keep one copy of each unit vector x fixed and move the other a little.
The first derivative of x·x(t) at x(0) = x is zero. Its second
derivative is −|x′(0)|². One can try to fit all these squared speeds
by a single quadratic function of the original direction, allowing
a common rotation of the measuring frame. Below we prove that for
a genuine change of angles no such fit is possible on Y.

For a concrete instance of keeping two copies separate, take an
indeterminate t. Before multiplying the two factors, t⊗1 and 1⊗t
are different. For example, substituting t in the first copy and
t+h in the second gives a difference of −h. Multiplying the two
factors in each tensor at the outset would have given zero and lost
this information.

Work in the orthonormal coordinates of one actual basis in X.
Let D be a derivation on the coordinate field of Y, with values in
the same field. This means D is additive and obeys the product rule.
If a squared cosine is transcendental, choose it in a transcendence
basis, differentiate in that variable and hold the other variables
constant. The derivation extends to algebraic elements by implicit
differentiation of their minimal polynomials in characteristic zero.
Thus we can choose D changing a squared cosine.

A proposed fit has a symmetric matrix H and a vector b satisfying

    |Dx|² = xᵀ H x + 2 b·(x × Dx)               for every x in Y.    (1)

These are linear equations in just **nine real unknowns**. They are
equivalent, after completing the square, to

    |Dx − b × x|² = xᵀ C x,     C = H + |b|² I − b bᵀ.             (2)

The correction b accounts for a common infinitesimal rotation.
Equations (1)–(2) make sense for ordinary velocities too.

## 2. Why one common fit is impossible

Suppose (2) holds. Use each original basis and each basis completed
in constructing Y. On a basis B the three corrected velocities must
be an infinitesimal rotation, since differentiating all six scalar
products gives a skew matrix. Write

    Dx − b × x = a_B × x               for x in B.

Summing (2) on this basis gives 2|a_B|² = tr C. Put
R² = (tr C)/2 and M = R² I − C. Then

    xᵀ M x = (a_B·x)²                   for x in B.                  (3)

If two bases share x, their a vectors differ by a multiple of x.
In particular their projections on x⊥ agree.

Fix an original basis B and a member x. At least two of the bases
used contain x. Indeed every ray of X lies in a basis and has
degree at least three, since otherwise a colouring after its deletion
could be extended. A private ray receives the added basis, distinct
from its original one. On x⊥ the quadratic form M−a_B a_Bᵀ vanishes
on at least three distinct projective directions, namely the mates
in the two bases, by (3) and equality of the projections. A binary
quadratic with three distinct projective zeros vanishes identically.
Apply this at the three members of B. The three coordinate planes
see all entries, so

    M = a_B a_Bᵀ                       for every original basis B.   (4)

Thus all the a_B are a single vector a up to sign. After removing
the rotation b × x, all velocities of X lie in the same plane a⊥,
or all vanish. With V the matrix of original unit columns and W
their corrected velocities, the derivative of the signed Gram
matrix is

    D(VᵀV) = Wᵀ V + Vᵀ W.

It has rank at most four, while 072b requires rank six whenever
a Gram entry changes. Our choice of D changes even a squared cosine.
This contradiction proves that (1) is inconsistent.

In particular the failure of (1) for a nonzero change of angles is
a conclusion about an ordinary linear system, independent of the
definition of Ramsey.

## 3. From failure of the fit to sixteen points

Choose one sign on every line of Y. By inconsistency and linear
algebra there are real weights satisfying

    Σ λₓ xxᵀ = 0,       Σ λₓ (x × Dx) = 0,       Σ λₓ |Dx|² = 1.    (5)

The right side is a vector in the column span of a ten-row matrix,
so at most ten columns suffice. Split each weight equally between x
and −x. This preserves (5) and also gives

    Σ λₓ x = 0,         Σ λₓ Dx = 0.                               (6)

Choose a basis of columns once again, now for these sixteen scalar
equations together, using only the signed points just obtained.
Keep a solution supported on s ≤ 16 points, still using at most
ten directions. Write the points as xᵢ and the weights as λᵢ.
We also have Σ λᵢ = 0 by taking the trace in (5).

Extend D to ℝ by extending a transcendence basis and using the
same algebraic extension rule. No continuity is claimed. In any
dimension at least three a congruent copy has the form

    zᵢ = t + U xᵢ,        Uᵀ U = I.

Even if the points do not span, one may extend the isometry of
their affine spans. The following identity survives **every**
such translation and rotation:

    Σ λᵢ |D zᵢ|² = 1.                                               (7)

Indeed expand D zᵢ = Dt + (DU)xᵢ + U Dxᵢ. The terms involving Dt
vanish in the weighted sum by (6) and Σ λᵢ = 0. The squared DU
term vanishes by the first moment matrix of (5). The mixed term
uses the skew matrix Uᵀ DU and vanishes by the cross products of
(5). The last squared term gives one.

Colour any point z by taking the s numbers λᵢ |Dz|² modulo two
in [0,2), and recording which of 2s equal half-open intervals each
belongs to. The number of colours is at most 32¹⁶ in all dimensions.
In a monochromatic copy, each λᵢ |D zᵢ|² differs from λᵢ |D z₁|²
by an even integer plus an error of magnitude strictly less than
1/s. Their sums would differ by an even integer plus an error
strictly below one in magnitude. The actual difference is one by
(7). This is impossible. Lower dimensions inherit the colouring
by restriction. This proves 3 ⇒ 1.

## 4. The converse from the tensor criterion

If F is algebraic, all coordinates in our chosen basis are
algebraic since their squares belong to F for the original rays.
Normalising a cross product preserves algebraicity. Thus the
coordinate field K of Y is a number field.

Here is the small part of the classification of family 172 needed
for the converse. With pₓ = (1,x) and m the multiplication
K ⊗_ℚ K → K, a full-affine-span configuration is Ramsey if there
exists a matrix P over this tensor ring such that

    (pₓ ⊗ 1)ᵀ P (1 ⊗ pₓ) = 0     for all x,
    m(P) has spatial block I.

See the [formal statement](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EuclideanRamsey.lean)
and the [scope of the listed proof](https://github.com/openai/math/blob/main/lean/docs/172.md).
Our signed basis already affinely spans three-space.

Write K = ℚ(θ) with minimal polynomial f and identify K ⊗_ℚ K
with K[t]/(f(t)), using θ on the left and t on the right. Take

    e = (f(t)/(t−θ)) / f′(θ).

Then m(e) = 1 and (t−θ)e = 0. Thus (a ⊗ 1)e = (1 ⊗ a)e for every
a in K. Use P = e diag(−1,1,1,1). Its evaluation is zero because
each x is unit, and its multiplied spatial block is I. This proves
1 ⇒ 2. Taking subsets gives 2 ⇒ 3.

## 5. A version at every order, using bisectors instead

Take any finite family of distinct real rays in three-space covered
by orthogonal bases. Suppose the perpendicularity graph is connected
and stays connected after deleting any one vertex. This includes
minimum-cardinality systems by [051](../connectivity/051-cuts-and-types.md).
No bound on the number of rays is needed.

This time take both unit vectors on all the original rays. For each
perpendicular pair x,y choose either bisector (x+y)/√2 using some
signs, and include both unit vectors on it. Use this set in place
of Y. The theorem and the witness sizes hold with this change,
without 072b or a graph enumeration.

To see this, assume (2). In an original basis B the three bisector
tests give all off-diagonal entries in (3) by polarization, since
D kills √2 and the corrected velocity on a bisector is also
rotation by a_B. Thus (4) holds again. Suppose a ≠ 0 and h is
the line of a. A ray x different from h has a well-defined sign
εₓ because its corrected velocity is εₓ a × x, a nonzero vector.

If x ⊥ y both differ from h and the signs differ, differentiation
of x·y = 0 gives a·(x × y) = 0. On the other hand (2) at their
bisector says that the inner product of their corrected velocities
is xᵀ C y. By (4) this is (a × x)·(a × y). Opposite signs imply
that this product vanishes. Thus (a·x)(a·y) = 0. Since a lies in
their span, one of x,y is h after all.

Connectivity away from h makes the sign constant. The same rotation
fits h too, since its corrected velocity is zero. This also handles
the case a = 0 directly. A common rotation cannot change a squared
cosine. The rest of §§1,3,4 applies unchanged.

For this version only the algebraic ⇒ Ramsey implication invokes
the outside result. The algebraic obstruction, the small witness and
the explicit colouring in the other direction are self-contained.
