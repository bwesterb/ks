# Seven independent frames around one direction

Take a finite family of real rays in dimension three, requiring
exactly one selection per listed orthogonal triple and forbidding
two perpendicular selections. Discard rays in no listed basis.
Associate to a frame F of unit representatives a,b,c the polynomial

    P_F(t) = (a·t)(b·t)(c·t).

Reversing an axis changes only a sign. These polynomials are
harmonic cubics, a space of dimension seven. The dimension is
ten cubic coefficients minus three traces. Orthogonality makes
the Laplacian zero.

**Theorem, by hand.** In any uncolourable family, the polynomials
of the frames of the perpendicular pairs span **all seven
dimensions**. Complete a pair by its unique third direction.
No further completions are needed. There is a local construction
of seven independent frames.

Take any ray-critical subset with all geometric constraints
imposed. Choose a ray v with at least four neighbours. Such a
ray always exists. Take

* two distinct frames containing v,
* for each of any four distinct neighbours a of v, one frame
  containing a but missing v,
* one basis whose three rays are all nonorthogonal to v.

Every such choice works. In the first two steps use frames
of perpendicular pairs. In the second step the incident pair
can be required to use a. The last step works with required
bases alone in any uncolourable system.

**Test on the original list.** If v occurs at least twice and
has four neighbours each belonging to a listed basis missing
v, then **the listed bases alone** already span the seven
dimensions. They need no pair completions. A neighbour is
eligible if it occurs twice, or if its perpendicular pair with
v lies outside the list. We do not assume any upper bound on
the family size.

## 1. Seeing all seven dimensions

Represent a cubic by its symmetric trilinear form C, writing
C(t,t,t) for the polynomial. Use the ordinary inner product of
coefficient tensors, with all ordered entries counted. For a
harmonic cubic the trace condition is

    Σᵢ C(x,eᵢ,eᵢ) = 0 for every x

in any orthonormal basis. Pairing C with P_F just gives C(a,b,c),
since symmetrization does not change this contraction.

Call a line x **special for C** if C(x,−,−) restricted to x⊥ is a
scalar multiple of the inner product. Equivalently C(x,y,z) = 0
for every frame containing x. Two distinct such frames with
value zero suffice. Otherwise the two-dimensional symmetric
form has unequal eigenvalues and has just one unordered
orthogonal eigenframe of lines.

Suppose C is perpendicular to the seven chosen frame polynomials.
The first two frames make v special, and therefore every frame
through v has zero pairing. For each of the four neighbours a,
the frame of v,a and the additional frame through a now make
a special too.

Here is the useful cubic on the plane v⊥, taking v unit.

    D(u) = C(u,u,u) + 2 (u·u) C(u,v,v).                            (1)

For a unit u in that plane let w complete v,u to a frame.
Since v is special, C(u,v,w) = 0. Thus u is special exactly when
C(u,v,v) = C(u,w,w). By the trace condition this is just D(u) = 0.
The binary cubic has four distinct projective roots, so it
vanishes identically.

Write t = u+zv and L(u) = C(u,v,v). By (1) the part of the
cubic even in z is

    −2 (u·u) L(u) + 3 z² L(u).

Its Laplacian is −16 L(u) + 6 L(u). Hence L = 0 by harmonicity.
The part odd in z is determined by C(v,v,v) since v is special.
We conclude that

    C(t,t,t) = C(v,v,v) (5(v·t)³ − 3(v·t)(t·t))/2.               (2)

This is the zonal harmonic about v. At the final basis x,y,z
the pairing of (2) is

    (5/2) C(v,v,v) (v·x)(v·y)(v·z).

It can only vanish if C is zero. This proves independence for
any configuration having the indicated seven frames. It also
shows that the first six span exactly the hyperplane of harmonic
cubics vanishing at v. Indeed they vanish there, and (2) is the
one-dimensional orthogonal complement.

## 2. Why a KS family supplies the construction

Every direction v, even one not listed, has a listed basis
whose three members are nonorthogonal to v. Otherwise select the
rays with squared inner product greater than 1/2 with v. Each
basis still missed has a perpendicular pair with both squares
equal to 1/2. Such pairs form a matching even among all the
ties. Indeed equality in the projection bound puts v in the
span of the pair. For a fixed tie its perpendicular mate is then
unique, along the projection of v on its perpendicular plane.
Take one from each such pair. No tie can conflict with a ray
above threshold. This would give a colouring.

Impose all geometric bases and pairs and take a ray-critical
subset. Every ray belongs to a basis, since otherwise it could
be restored at zero. Every ray lies in at least two distinct
pair frames. Indeed if it has no neighbours beyond its two
basis mates it can always be restored by looking at those mates.

If all degrees were at most three, the bases would be disjoint
and the remaining edges a matching. Group the rays in extra
pairs and unmatched singletons. Any k bases touch at least
3k/2 groups. By Hall's theorem assign distinct groups to the
bases and take a member of the assigned group in each basis.
This is a colouring. Hence some ray has at least four neighbours
and §1 applies. Every frame used belongs to a perpendicular
pair of the original set.

For the listed version simply use the indicated listed frames
in §1. The proof of the final basis used no additional constraints.

## 3. A coordinate-free rank test on the squared cosines

Fix an ordering on each frame and choose signs giving a positively
oriented orthonormal basis. For frames F,G let M be their 3 by 3
matrix of **squared** inner products. Then

    6 ⟨P_F,P_G⟩ = det M.                                         (3)

In particular this normalized Gram matrix is positive semidefinite
of rank at most seven. Its rank is exactly seven in the theorem.
The indicated seven by seven principal minor is positive. Reordering
axes gives a simultaneous sign change of the affected row and
column when the permutation is odd.

Here is a direct identity. Let R be the change of frame, with
entries rᵢⱼ, and rows x,y,z in order, so z = x × y.
The left side of (3) is the permanent of R by symmetrizing the
tensor. In the determinant of M replace the last row by the sum
of all rows. Its entries
are now ones. Thus, cycling the column indices,

    det M = Σ cyclic (x₁² y₂² − x₂² y₁²)
          = Σ cyclic (x₁ y₂ + x₂ y₁) z₃,

which is the same permanent.

All entries of M, even for the separate completions of extra
pairs, belong to the field generated by the squared cosines
of the original rays. When one axis of a triple is missing
use the unit column or row sum. Do this first against known
rays, then between two completions. In particular all frame
polynomials are linear combinations of the seven with
coefficients in that field, by solving with (3). This does
not assert that the original unit representatives lie in
that field.
