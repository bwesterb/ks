# Ten crossings and a rank-one matrix

Split distinct real rays in dimension three into pieces. All
required bases lie within pieces. Impose q perpendicular pairs
between pieces, called crossings. Within each piece a selection
is an independent set meeting all required bases there. Mark
the endpoints of crossings.

**Theorem, by hand.** Suppose each piece has triples of local
selections covering each of its marks exactly once. Allow every
such triple. Suppose also that on each piece the affine hull
of the selection vectors in these triples, restricted to the
marks, contains the squared projections onto every direction.
Then **uncolourability requires at least eleven crossings**.

For just two pieces, the second piece may instead use any family
of selections admitting a positive probability distribution
with marginal 1/3 on every mark, provided the same affine
condition holds on that family.

The pieces may be arbitrarily large. A proper three-colouring
within a piece supplies a triple. The choices away from the
marks need not form a partition. The affine condition allows
**signed** coefficients and concerns just the marks. If it
fails, §2 still gives a rank test on the two lists of types.
The hypothesis is a genuine restriction, see §5.

## 1. What to price

In the December 30 preprint
[The arithmetic tensor curve and the zeros of Euler products](https://github.com/openai/math/blob/main/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex)
the two-site price in the introduction and the section on
choosing a tensor price is
distance times the natural logarithm of the matrix rank.
One can apply it to any rational matrix here. The parity matrix
of [082b](082b-the-code-of-unselected-rays.md) has useful rank
before the last tests. The matrix of compatible choices after
all tests is zero for an obstruction.

Instead form the matrix indexed by **legal local selections**
S,T with entries

    M(S,T) = number of conflicting crossings − 1.

On an obstruction all entries are nonnegative integers. At
ten crossings this matrix is nonzero and has **price zero**
on the lists in the theorem. The geometric projections would
force positive price. The proof uses only matrix rank.
The preprint's height estimates for arithmetic approximations
to tensor powers are not needed here.

## 2. A surplus of one

First consider two pieces. Number the crossings from 1 to q
and let s,t be the corresponding 0/1 vectors of the two
selections, repeating entries at repeated endpoints. Then
M(s,t) = s·t−1. Use uniform marginals on each side, sampling
independently. The mean is q/9−1. Hence q ≥ 9, with M identically
zero on both supports at equality.

Take q = 10. Fix a triple on the first piece. Each of its three
rows meets at least three crossing positions, by averaging
against the other side. Their sizes sum to ten, so they have
sizes 3,3,4 in some order. Both rows of size three have mean
zero in M and thus vanish on the entire second list. All the
excess is in the remaining row. Summing the three rows in any
column t gives |t|−3. Consequently, throughout the lists,

    s·t − 1 = (|s|−3)(|t|−3).                                   (1)

Here |s| counts positions. This holds for **every** triple,
and the mean is 1/9, proving rank exactly one. In particular,
if both sides use triples then any pair of triples has nine
combinations. Exactly one conflicts twice and all others
conflict once. The exceptional row is determined on its own
side, independently of the opposite triple.

A test requiring **no** projection assumption is to centre
both lists by subtracting the vector of all thirds. Let a,b
be the linear dimensions of the two centred lists. Then

    a + b ≤ 10.

Indeed (1) says that the centred lists are orthogonal under
the matrix I−J where J is the all-ones matrix of size ten.
This matrix is invertible. This test and the full rank-one
identity work on lists of projected types before finding
coordinates.

## 3. What perpendicular rays forbid

Let Pₓ be the rank-one orthogonal projector of a ray. Form

    Z = Σ Pₓ ⊗ Pᵧ,

summing over the crossings xy, oriented from the first side
to the second. In the following formulas I is the 3 by 3
identity. For q = 10 put

    A = Σ Pₓ − 3I,           B = Σ Pᵧ − 3I.

Both have trace one. By separate affinity (1) holds for
squared projections onto arbitrary, independently chosen
unit vectors u,v. Equivalently

    Z − I ⊗ I = A ⊗ B.                                           (2)

Indeed the matrices uuᵀ span the symmetric matrices and we
have equality of the pairings with uuᵀ ⊗ vvᵀ. The same
argument at q = 9 gives Z = I ⊗ I. Contracting by matrix
multiplication sends Z to zero because PₓPᵧ = 0 for each
crossing. This rules out q = 9 and in (2) forces AB = −I.

Here is the obstruction to (2), adapting the contraction in
[084b §2](../spherical-mixtures/084b-coupling-the-pieces.md).
A is invertible and B = −A⁻¹. Use an orthonormal eigenbasis
of A with eigenvalues aᵢ. The eigenvalues of Z on the product
basis are

    1 − aᵢ/aⱼ ≥ 0,

since Z is positive semidefinite. Two eigenvalues of A of
the same sign are therefore equal by using both orders.
They cannot all be equal since Z has positive trace.
There are exactly two eigenspaces, a line L and a plane U.

Z kills L ⊗ L and U ⊗ U. As it is a sum of projectors, each
x ⊗ y occurring must be orthogonal to both spaces. Hence one
endpoint is L and the other lies in U. Both orders are
necessary, since Z is strictly positive on both L ⊗ U and
U ⊗ L. This puts the same ray L in two disjoint pieces,
a contradiction.

In particular for ten crossings **the coefficient tensor
Z−I ⊗ I has matrix rank at least two** in symmetric matrix
coordinates, grouping the two indices within each projector.
Even without (1), a rank-one factorisation would imply (2)
by taking partial traces and using total trace one. This
rank assertion holds for any ten crossings between disjoint
real pieces. No local colouring assumption enters it.

## 4. More than two pieces

Fix one triple in each piece and take the three choices
independently. Average conflicts still give q ≥ 9. On this
ternary product let f count conflicts minus one. It is the
sum of a constant and functions of pairs of pieces. At nine
crossings f vanishes everywhere. At ten, if there are k
pieces, f is a nonnegative integer function with sum 3^(k−2).

In the latter case some two pieces i,j have a nonzero mixed
difference of f, meaning an alternating sum on a two by two
subarray. Otherwise the pair terms would all be sums of
one-variable terms. A nonzero difference in one variable
would then force at least 3^(k−1) in the sum, and a constant
integer function is also impossible.

The mixed difference is independent of every other choice.
Thus each parallel three by three array has at least one
positive entry. The total forces precisely one entry equal
to one, all others zero. Its location is the same in every
array. Indeed the arrays have identical mixed differences,
and a singleton is determined by these differences. For
two different cells one can choose two rows and two columns
containing the first cell but excluding the second.

For every pair of pieces other than i,j the array of counts
of their own conflicting crossings has zero mixed differences.
Such an integer array is a sum of row and column terms, so its
total is divisible by three. Its total is just the number of
crossings between those pieces. Consequently i,j is the
unique pair with crossing count nonzero modulo three, fixed
**independently of the chosen triples**. At q = 9 every pair
has zero mixed differences for every choice.

For any pair with these vanishing mixed differences, extend
the identity to differences of squared projection vectors
by the affine hypothesis. Centring at uniform thirds gives

    Σ (Pₓ−I/3) ⊗ (Pᵧ−I/3) = 0

on its crossings. Indeed a tuple giving one choice in each
of any two local triples can vary those two choices freely.
Hence all mixed differences between entries of those triples
vanish. Centring within each triple gives the equation on
all pairs of centred selection vectors. Those vectors span
the centred projections by assumption. Taking the trace of
the matrix product now gives **−1/3 per crossing** on the
left. So there are no such crossings.

This rules out nine. At ten only i,j can have crossings.
The remaining pieces have local selections and no external
constraints. Apply §§2–3 to i,j.

## 5. Testing the hypothesis

One can work just on distinct marked endpoints in each
piece. Put the available 0/1 patterns in the rows of a
matrix D, using only the selections specified in the theorem.
Adjoin a constant column of ones, with associated matrix I.
A sufficient and necessary test is

    D c = 0   implies   Σₓ cₓ Pₓ = 0.                            (3)

By duality this tests whether the projected vector, with
final entry one, is in the linear span of the augmented rows.
Equivalently drop the constant column, centre **each entry
by 1/3** and replace Pₓ by Pₓ−I/3 throughout (3). The uniform
vector of thirds lies in the affine hull.

In particular, with the centred matrix one can certify the
hypothesis without coordinates when all relations are
generated by sums on marked bases. A sufficient test is to
take all rays in each piece and check that the centred
colour classes have rank n−t for independent basis rows
on a piece of n rays with t bases. A rank lower bound from
the integer matrix 3D−J modulo two suffices, where D here
is the original uncentred incidence matrix. The restriction
of this certificate to any marks still works.

If A implies F on distinct marked rays, all supported
selections of a uniform distribution have equal values on
A,F. The affine condition then fails. An eleven-ray example
is given in [084 §3](../spherical-mixtures/084-half-the-squared-projection.md).
One cannot use the larger affine hull of **all** selections
from [057zzbp](../small-cuts/057zzbp-affine-colourings.md)
in place of the hull of the indicated rows.

In particular [084c](../spherical-mixtures/084c-nine-crossings.md)
excludes nine crossings on two sides of at most sixteen rays
unconditionally. The ten-crossing case must fail the affine
test on at least one piece. This still leaves open whether
such a cut exists.
