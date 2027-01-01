# Two quartic inequalities in every direction

**Theorem, by hand.** In an uncolourable family of real rays in
dimension three let T count the required orthogonal triples B.
Impose every perpendicularity, including those outside the triples.
For every unit vector p,

    T/3 + β ≤ Σ_B Kₚ(B) ≤ T − 21/16,       Kₚ(B) = Σ_{u in B} (p·u)⁴,     (1)

using unit representatives. Here

    a = 3√3/4,    v = π/6 − √3/4,    b = (9/2)(v+√(v²+a²/9)),
    β = π/b = 1.3098829…

Neither a common axial quartic value nor agreement along shared
rays is assumed. The proof uses two **quadratic functions of
squared height** as angular half-widths. The same inequalities
give tests for general, nonaxial quartics in §4.

## 1. Circle rules

We can take p generic by continuity in (1). Orient rays towards p
and call x = (p·u)² the height of u. We have 0 < x < 1 and
the heights in a basis sum to one. For a perpendicular pair
of heights x,y the smaller distance of azimuths is

    D(x,y) = π/2 + asin √(xy/((1−x)(1−y))).

In particular x+y ≤ 1. Give each ray an open arc centred
at its azimuth with half-width f(x) in [0,π]. If

    f(x) + f(y) ≤ D(x,y)         whenever f(x),f(y) > 0,          (2)

then choosing the rays whose arcs contain a common angle
gives an independent set. The basis B is missed at angles
of total length 2L(B), where L(B) = π − Σ_{u in B} f(x).
As at least one basis must be missed at every angle,

    Σ_B L(B) ≥ π.                                               (3)

This is the first step of [101b](101b-the-axial-quartic-through-thirty-one.md).
We do not require any overlap estimates here.

## 2. A lower bound from a concave quadratic

Take

    f(x) = π/3 + a(x−1/3) − b(x−1/3)².

The values at 0 and 1 are positive. The defining equation of b
gives

    f(0) + max f = (π/3−a/3−b/9) + (π/3+a²/(4b)) = π/2.

To prove (2) fix x+y = 2m. Then f(x)+f(y) is affine in
w = (x−y)²/4, whereas D is concave in w. Indeed for 0 < 2m < 1
the derivative is

    −√(1−2m) / (2√(m²−w) ((1−m)²−w)),

decreasing for 0 ≤ w < m². Thus the endpoints suffice. When
one height vanishes use f(0)+max f = π/2. For x = y = m,
the function

    D(m,m)/2 = π/4 + asin(m/(1−m))/2

is convex and its tangent at 1/3 is π/3 + a(m−1/3). This
bounds f(m) from above. At 2m = 1 use continuity or D = π.

The linear terms cancel on each basis, so L(B) = b(Kₚ(B)−1/3).
Now (3) proves the left inequality of (1). The constant b
is the least possible for this exact quadratic identity with
a half-width everywhere positive. Equality at m = 1/3 forces
the linear coefficient by tangency. Keep the second height fixed at 1/3+a/(2b), the maximiser
above, while the first tends to zero. A smaller quadratic
coefficient in magnitude would strictly increase the sum of
these two widths, violating (2).

## 3. An upper bound from a clipped convex quadratic

Take

    F(x) = π (x−1/6)(46+48x)/63,      f(x) = min(π,max(0,F(x))).

If both heights are active, both exceed q = 1/6. With x+y
fixed, F(x)+F(y) is largest when one is q. The azimuthal
distance D is smallest there, since xy is smallest there
and xy/((1−x)(1−y)) = xy/(1−x−y+xy).
It suffices to check

    F(y) ≤ D(q,y)                 for 1/6 ≤ y ≤ 5/6.           (4)

Write y = 5/(6+t²), t ≥ 0. Then D(q,y) = π − atan(t).
For t ≥ 2 use F(y) ≤ F(1/2) = 10π/27. For 0 ≤ t ≤ 2
use the tangent at 1/√3,

    atan(t) ≤ π/6 + 3t/4 − √3/4.

For an explicit check put w = 1+t²/6. After multiplying
the resulting lower bound for D(q,y)−F(y) by w² we obtain

    (5π/6+√3/4−3t/4)w² − π(5−w)(46w+40)/378.

In powers of u = t−1/2 the constant exceeds 0.01 and the
next five coefficients respectively lie in

    (−0.02,0),    (0.62,0.63),    (−0.12,0),    (0.04,0.05),    {−1/48}.

These follow by expansion using 3.14 < π < 22/7 and
1.73 < √3 < 1.74. Since |u| ≤ 1.5, the last two terms
together are nonnegative and the whole expression is at least
0.01 − 0.02|u| + 0.44u² > 0. This proves (4).

The unclipped F satisfies

    π − Σ_{u in B} F(x) = (16π/21)(1−Kₚ(B)).

Clipping negative values only increases the sum of widths.
Clipping above π gives a full arc and L(B) = 0. Thus
L(B) ≤ (16π/21)(1−Kₚ(B)), proving the other half of (1).

## 4. General quartics

Write R(x) = |x|⁴. Use fully symmetric tensors for homogeneous
quartics Q and define the symmetric bilinear form on symmetric
three-by-three matrices by

    C_Q(X,Y) = Σ_{i,j,k,l} Qᵢⱼₖₗ Xᵢⱼ Yₖₗ.

This is the middle catalecticant. If it is positive semidefinite,
put M = C_Q(I,I). We claim

    (T/3+β) M ≤ Σ_B Σ_{u in B} Q(u) ≤ (T−21/16) M.               (5)

Indeed Q is then a finite nonnegative combination of (p·x)⁴
with unit p, as shown below. The sum of the coefficients is M.
This also works for an arbitrary positive mixture of pole
directions in (1).

For a nonzero **harmonic quartic H**, let λ₋,λ₊ be the least
and greatest eigenvalues of C_H on traceless symmetric matrices
with the Frobenius inner product. They have opposite signs.
Indeed C_H(I,−) = 0 by harmonicity, and the operator trace
is C_H(I,I) by full symmetry. If all basis sums of H have a
common value s, then

    A λ₋ ≤ s ≤ A λ₊,              A = 2 − 15β/(2T),
    −D λ₊ ≤ s ≤ −D λ₋,            D = 3 − 315/(32T).              (6)

The same holds for the mean s without any equality assumption.
To see this use

    C_R(X,X) = ((tr X)² + 2 tr(X²))/3,       C_R(I,I) = 5.

Thus H+cR has positive semidefinite catalecticant for
c = −3λ₋/2. In (5) its left and right bounds apply to
T(s+3c), with M = 5c. Applying the same argument to −H
gives the other two bounds.

For example, at T = 12 the first coefficient A is below
1.182. An elementary eigenvalue comparison would give 2
since each basis corresponds to a two-dimensional space of
traceless diagonal matrices. The two extreme eigenvalues
at either end can also be added for a separate bound.

Every homogeneous quartic is a harmonic quartic plus |x|²
times a quadratic. The second summand contributes a constant
on every orthonormal basis. Thus one may first project to the
harmonic part when testing a missing quartic. Alternatively
one may add **any** multiple |x|²q(x) with q quadratic that
makes the catalecticant positive semidefinite, then use (5)
with the corresponding constant shift. The inequalities exclude
some levels. They leave the full rank-ten question open.

## 5. The positive fourth-power representation

Here is a self-contained justification of the fact used in (5).
Regard the tensor Q as a linear functional L on quartic monomials,
so L(XᵢXⱼXₖXₗ) = Qᵢⱼₖₗ. Positive semidefiniteness means
L(g²) ≥ 0 for every homogeneous quadratic g. A positive
combination of point evaluations gives precisely the desired
sum of fourth powers.

First, a linear functional on binary homogeneous forms of
degree 2d that is nonnegative on squares of degree d forms
is a positive combination of real evaluations. Every nonnegative
binary form of degree 2d is a sum of two squares by factoring
over the complex numbers. Real linear factors have even
multiplicities and the remaining factors occur in conjugate
pairs. The cone generated by evaluations on the unit circle
is closed, since these form a compact set lying in the affine
hyperplane of value one on (X²+Y²)ᵈ. Finite-dimensional
separation now gives the assertion.

If C_Q is positive definite, subtract a positive multiple
of one point evaluation until the form becomes singular.
Indeed this subtracts a positive rank-one form and the first
singular value of the parameter exists. It suffices to treat
the singular case. There is then a nonzero quadratic r with
L(rg) = 0 for every quadratic g. Use a real linear change of
coordinates and if necessary reverse the sign of r.

* If r is a sum of coordinate squares, L(r(X²+Y²+Z²)) = 0
  is a sum of nonnegative terms L((XᵢXⱼ)²). Each vanishes.
  The corresponding rows vanish by positive semidefiniteness,
  so L uses at most two variables. Apply the binary result.
* If r is nondegenerate and indefinite, write it as Y²−XZ.
  Substitute (X,Y,Z) = (u²,uv,v²). On forms of degree d
  this maps onto all binary forms of degree 2d, with kernel
  the multiples of r. Indeed reduce the exponent of Y to
  zero or one and the surviving monomials map to distinct
  binary monomials. Thus L descends to a functional on binary
  octics nonnegative on squares of binary quartics. Lift its
  evaluation representation by the same substitution.
* In the remaining case r can be written XY. In a Gram
  representation of L(gh) on the quadratic monomials, the
  vector for XY is zero. The vectors for X²,XZ span a space
  orthogonal to the span for Y²,YZ. Split the vector for Z²
  by orthogonal projection onto the first space and its
  complement. This gives two positive semidefinite Gram
  matrices on X²,XZ,Z² and Y²,YZ,Z². Each is a binary
  quartic functional since the entry for X²,Z² still equals
  that for XZ,XZ, and likewise for Y. Their evaluations
  on the two coordinate planes give the original L. The
  Z⁴ contributions add by orthogonality.

Finally normalize each nonzero evaluation point to a unit
vector and absorb its fourth power of the norm in the weight.
This proves (5).
