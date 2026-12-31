# A four by four matrix test for two bases at any four directions

Use four distinct unit rays p,q,s,t in real dimension three,
oriented with all pairwise inner products positive. Abbreviate
an inner product by juxtaposition and put

    X = √(pq · st),      Y = √(ps · qt),      Z = √(pt · qs),
    r(i,j,k) = det(i,j,k) / (2√(ij · ik · jk)).

We seek orthonormal bases (x,u,v), (y,w,z) with
x perpendicular to y and p,q,s,t perpendicular to
u,v,w,z respectively. This is the contact problem of
[057zzr](057zzr-two-bases-over-a-field.md). Count any
solution, even a coincidence of rays. All coincidences
are automatically excluded in the minimum-system application
there. There is **no coplanarity assumption**.

**Theorem, hand proof.** The contact problem is impossible
exactly when one can choose real L,M with

    Y L + Z M = (Y²−Z²)/(2X)                                      (1)

making the following symmetric matrix positive definite.

                  1       r(p,s,t)   r(p,q,s)      L
               r(p,s,t)      1          M       r(p,q,t)
               r(p,q,s)      M          1       r(q,s,t)
                  L       r(p,q,t)   r(q,s,t)      1

In particular the criterion

    |Y − Z| ≥ 2X                                                  (2)

**suffices** for a placement in any dimension-three
configuration of these rays, since |L|,|M| must both
be below one for positive definiteness. In the coplanar
case (2) also becomes necessary, as proved directly in
[057zzy](057zzy-coplanar-pairing.md). A stronger sufficient
bound appears in §3. Section 4 gives a formulation over
the field of the original rays, with one rational parameter
as a certificate of impossibility.

## 1. Independent parameters

Without normalizing x,y themselves, put

    x = a²p + b²q + ab (p×q)/√(pq),
    y = c²s + d²t + cd (s×t)/√(st).

Use arbitrary real projective parameters [a:b],[c:d].
These formulas describe exactly the possible x and y
before imposing x perpendicular to y. Indeed, writing
x = A p + B q + U(p×q) the first conic of 057zzr is

    (p · x)(q · x) − pq (x · x)
        = (1−(pq)²)(AB − pq U²) = 0.

After a possible change of sign A,B are nonnegative,
giving the claimed parametrization.

Write H for the displayed matrix. Set

    h = (ac √(ps), ad √(pt), bc √(qs), bd √(qt)).

Expanding x · y gives exactly hᵀ H h. The coefficient
of abcd is (p×q) · (s×t) / X = (Y²−Z²)/X,
explaining (1). The possible h up to scale are all
the nonzero vectors on the quadratic cone

    h₁ h₄/Y − h₂ h₃/Z = 0.

This is just the rank-one condition on the two by two
array after undoing the four positive scalings.
Positive definiteness thus excludes a placement.

## 2. Why the test is exact

Use the following elementary fact about real symmetric
matrices A,B with B indefinite.

    min  hᵀ A h   over unit h with hᵀ B h = 0
       = max  λ_min(A + k B)   over real k.

The right side is at most the left by testing the
quadratic form at any such h. It attains its maximum
at some k₀, since it is continuous and tends to minus
infinity in both directions. Let V be the eigenspace
for the smallest eigenvalue there.

The restriction of B to V is neither positive nor
negative definite. Indeed take unit minimizing vectors
for k₀+ε as ε decreases to zero. On them the B form
is nonpositive, since the minimum has not increased
whereas the form at k₀ is at least its minimum.
A limit point lies in V and retains this sign. Using
k₀−ε gives the opposite sign. Thus V has a unit vector
with B form zero, proving the equality.

Apply this with A one choice of H satisfying (1) and B
the cone form of §1. Then A+kB ranges over all choices
in the theorem. If none is positive definite, the cone
contains a nonzero h with hᵀ H h ≤ 0. So x · y ≤ 0
for some pair of parameters. It is positive at
[a:b] = [c:d] = [1:0]. Vary continuously on the product
of the two parameter circles to get equality. This
proves the theorem.

## 3. A stronger scalar inequality

For either sign e = ±1 put

    Dₑ = r(p,s,t) + r(q,s,t) − e (r(p,q,s) + r(p,q,t)).

A placement exists whenever

    e (Y²−Z²)/(2X) + √(YZ) |Dₑ| ≥ Y+Z.                           (3)

Indeed positive definiteness would give, by testing
the vectors (1,0,0,−e) and (0,1,−e,0),

    Dₑ² < 4(1−eL)(1−eM).

The arithmetic-geometric mean inequality would then give

    √(YZ) |Dₑ| < Y(1−eL) + Z(1−eM),

contrary to (1) and (3). Taking e to give a nonnegative
first term in (3) recovers (2) or improves it.

## 4. A certificate without square roots

Use arbitrary representatives p,q,s,t over a real
subfield K in a positive definite metric over K.
Choose any nonzero K-normal n to p,q and put

    W = (p · p)(q · q) − (p · q)²,
    x = (p · q)(n · n) a² p + W b² q + W ab n.

Use the same construction at s,t for y. These are
again the full parametrizations. Indeed for
x = A p + B q + U n the conic equation is

    W AB − (p · q)(n · n) U² = 0.

Represent the expanded form x · y by a symmetric matrix
in coordinates (ac,ad,bc,bd). Every entry can be chosen
over K. The only freedom is how to divide the abcd term
between the two opposite pairs of indices. By §2 the
contact problem is impossible exactly when one such
matrix is positive definite. In that case the free
entry can even be chosen rational by openness. Thus
an impossibility certificate requires only that one
number and the leading principal minors of the matrix.
