# A single determinant per pair of frames recovers the angle field

Let X be a finite set of real rays in dimension three. Complete
each perpendicular pair to an orthogonal frame. We use only
the original rays as incidence labels. Make two assumptions.

* Every ray belongs to a basis of original rays.
* Through each ray we can choose two distinct incident frames.

These assumptions hold for a ray-critical KS system. For every
ray pick **any two** such frames. Keep their union and order the
slots of each frame once. Use unit representatives and put

    c(x,y) = (x·y)²,
    K(F,G) = det [ c(fᵢ,gⱼ) ]ᵢⱼ.

**Theorem, by hand.** All c(x,y) are uniquely determined by the
incidences and the single number K(F,G) for each pair of kept
frames. Moreover

    ℚ( c(x,y) for x,y in X ) = ℚ( K(F,G) for kept frames F,G ).     (1)

The reverse recovery requires no algebraic extension. The
uniqueness refers to the squared cosines in the specified real
setting. Orders of slots matter only up to changing the signs
of a whole row and column of K together. Arbitrary independent
sign changes of its entries are not assumed.

For a ray-critical KS system one need keep just **seven rows**
of K, chosen as in §4. The table can include completions of
extra pairs. [049f](../fields/049f-local-squared-cosines.md)
recovers the field from pairs with a common neighbour under
additional graph conditions. The present table also includes
determinants for pairs of frames that need not meet.

## 1. Two planes and two numbers

One inclusion in (1) follows by filling missing rows or columns
by the fact that squared cosines to a frame sum to one. For
the other, use [067](067-seven-independent-frames.md). In the
space of harmonic cubics, K is the Gram matrix of unit vectors
√6 P_F, with the signs fixed by taking the slot representatives
as a positively oriented basis.

For a ray v the frame polynomials containing v span a plane Uᵥ.
If v is the third axis, an orthonormal basis for this plane is
given by the polynomials

    √6 zxy,      √(3/2) z(x²−y²).                                (2)

The inner product is that of symmetric tensors, so the squared
norm of a monomial is the reciprocal of its multinomial coefficient.
Turning the frame by φ in the first two axes uses coefficients
cos(2φ), ±sin(2φ) in (2). In particular **any two distinct
frames through v** give this plane.

For two rays v,w form the two by two matrix of inner products
between orthonormal bases of Uᵥ and U_w. We can compute the sum and
product of its squared singular values directly. Write A,B for the two
within-plane Gram matrices of the
chosen frame vectors and D for the cross block of K. Then

    A⁻¹ D B⁻¹ Dᵀ

has the two squared singular values as its eigenvalues. Indeed
it represents projection to U_w followed by projection back
to Uᵥ. Thus the sum and product of those two numbers lie in the
determinant field.

Write t = c(v,w). The unordered pair of eigenvalues, multiplied
by four to simplify the algebra, is

    a(t) = 4(2t−1)²,       b(t) = t(3t−1)².                        (3)

To check this, choose the second coordinate axis perpendicular
to v and w. For coincident rays the formula is immediate.
Otherwise compare (2) with the same two polynomials after
substitution

    z ↦ h z + k x,       x ↦ h x − k z,       h² = t, k² = 1−t.

The off-diagonal entries vanish by parity in y. The diagonal
entries are h²−k² and (h³−2hk²+h)/2 = h(3h²−1)/2. This
proves (3).

## 2. The only possible confusion

Consider another value u giving the same sum and product in
(3), even allowing non-real algebraic conjugates. The two
numbers a(u), b(u) are the same unordered pair. In particular
a(u) is real and nonnegative, so u is real.

If a(t) = a(u), distinct values require u = 1−t. But

    b(t)−b(1−t) = (2t−1)(9t²−9t+4),

whose second factor is positive. Thus this cannot give distinct
values.

For the swapped case assume t ≠ u, a(t) = b(u), b(t) = a(u).
Put s = t+u and p = tu. Subtract the equations and divide
by t−u, then use their sum. This gives

    9p = 9s² + 10s − 15,
    (s+3)(81s²−207s+122) = 0.                                    (4)

The discriminant s²−4p = (60−40s−27s²)/9 must be nonnegative.
It excludes −3 and the larger quadratic root, which exceeds
3/2. The only possible s is between 0.922 and 0.923 by
substitution. In particular

    p > 0.20,       0.077 < 1−s < 0.078.

There is just **one unordered pair** of distinct candidates.
Call them t₀,u₀. They are the two roots of Z²−sZ+p with
these values of s,p, approximately 0.393661 and 0.528388.
In particular both exceed 1/3, as also follows by substituting
1/3 in that quadratic.

## 3. Two orthogonal rows rule out the confusion

Every pair of original rays occurs across two bases of original
rays. These bases need not themselves have been kept. Let M be
the three by three matrix of squared cosines between them.
A second realization with the same determinant data preserves
each unordered pair (3) and all row and column sums of M.
The same is true of a field conjugation fixing the data.

In any changed row, increases and decreases have the same size
|u₀−t₀|. There must be exactly two changes, interchanging t₀ and
u₀, and the third entry is r = 1−s. The same holds for columns.
Take two changed rows with changes in one common column.
In this column their entries are t₀ and u₀.

The three absolute products of the entries of the **original
unsquared orthogonal rows** must admit signs making the sum zero.

* If the second change is in the same column for the two rows,
  the products are √p, √p, r. This is impossible as 0 < r < 2√p.
* Otherwise they are √p, √(r t₀), √(r u₀). The last two together
  are at most √(2rs), strictly less than √p by §2.

This excludes every change. The field step is elementary.
Each entry satisfies the polynomial equations for the sum and
product in (3). If some entry were outside the determinant field,
its minimal polynomial would have a distinct root in an algebraic
closure, by characteristic zero. The embedding taking the entry
to that root extends to the finitely many other entries of the
matrix by adjoining them successively and taking roots of their
minimal polynomials. The row argument excludes this embedding.
This proves (1).

## 4. Seven rows

The span of the kept polynomials contains the plane Uᵥ at every
original ray. It therefore includes every completed frame
polynomial. For ray-critical KS sets this space has dimension
seven by 067. Choose seven independent kept frames I. For
example add a frame whenever the corresponding principal
determinant stays positive. Then

    K = K[:,I] K[I,I]⁻¹ K[I,:].

This is just expansion in the chosen basis. Consequently the
seven rows generate the whole field. One can instead include
the seven explicit frames of 067 in the table from the start
and take those as I.

This result does not force any particular number field. It
gives a way of encoding every angle by data on pairs of
unordered frames. It uses no connectivity assumptions once
the two incident frames and a geometric basis are available
at every ray.
