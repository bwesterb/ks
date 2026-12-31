# Exactly when four coplanar rays can block two bases

Take four distinct coplanar real rays p,q,s,t, oriented so
that all six inner products are positive. Use unit vectors
and abbreviate the inner product of p,q as pq. Put

    X = √(pq · st),      Y = √(ps · qt),      Z = √(pt · qs).

Thus X,Y,Z correspond to the three ways to pair the rays.

**Theorem, hand proof.** There are orthonormal bases

    (x,u,v),          (y,w,z)

with x perpendicular to y, and p,q,s,t perpendicular
respectively to u,v,w,z, **if and only if**

    |Y − Z| ≥ 2X.                                                (1)

At equality there are exactly two placements as rays,
interchanged by reflection in the old plane. At strict
inequality there are continuously many, and one can avoid
any incidental contacts or coincidences with a given finite
set of old rays. The condition is unchanged if arbitrary
positive multiples are used for p,q,s,t.

This gives a direct test for the exceptional partition of
[072c](../rigid-pieces/072c-splitting-rigid-pieces.md)
when its four attachments are coplanar. For a minimum-order
system the orientation assumption follows from
[057zzq §5](057zzq-four-angles.md).

## 1. Split off the normal component

Take h a unit normal to the old plane and write

    x = a p + b q + U h,        y = c s + d t + V h.

Neither new ray needs normalizing in this calculation.
For the first basis the condition is

    (p · x)(q · x) = pq (x · x).

Indeed the projections of p,q into x⊥ must be perpendicular.
This condition also suffices to obtain v,u, respectively,
as in [057zzr](057zzr-two-bases-over-a-field.md). Expanding
and doing the same for the second basis gives

    U² = ab (1−(pq)²)/pq,          V² = cd (1−(st)²)/st.

We may thus take a,b,c,d nonnegative. At any solution all
are strictly positive. Otherwise one of U,V is zero and
the planar projections have strictly positive inner product,
contradicting x perpendicular to y.

The signs of U,V must be opposite. Divide the orthogonality
equation by √(abcd) and put

    R = √(ac/(bd)),              S = √(ad/(bc)).

This gives

    ps R + qt/R + pt S + qs/S = √((1−(pq)²)(1−(st)²))/X.             (2)

The positive variables R,S are independent, since they
specify exactly a/b = RS and c/d = R/S.

## 2. Two arithmetic-geometric means

The left side of (2) takes precisely the interval

    [2Y+2Z, ∞).

Its minimum occurs only for R² = qt/ps, S² = qs/pt.
The right side equals |Y²−Z²|/X. Indeed the scalar
product of the two cross products p×q and s×t is
ps · qt − pt · qs, and these cross products are parallel.

Cancelling Y+Z proves (1). At equality the two ratios
are unique and there are two opposite choices of the
signs of U,V. These are different placements since both
normal components and both planar projections are nonzero.

In particular some absolute overlap among the four rays
is strictly below 1/3, giving a short second proof of
[057zzu](057zzu-forced-projections.md). If m is the least
overlap, then 2m ≤ 2X ≤ |Y−Z| < 1−m.

## 3. Which pairing to use

If the pairing is free, sort the three numbers as A > B > C.
Then some pairing works **exactly when A ≥ B+2C**. Use
the pairing giving C. The pairing giving B is also possible
precisely when A ≥ C+2B. The largest pairing never works.

To see strictness of the ordering, arrange the rays in
their angular order θ₁ < θ₂ < θ₃ < θ₄ in an arc shorter
than a right angle. Take p,q,s,t in this order. Then

    X²−Y² = sin(θ₃−θ₂) sin(θ₄−θ₁) > 0,
    Y²−Z² = sin(θ₂−θ₁) sin(θ₄−θ₃) > 0.

Thus the most permissive pairing puts the two extremes
together and the two inner rays together. Pairing adjacent
rays at both ends is impossible.

## 4. Avoiding incidental contacts

At any solution x,y are off the old plane and each has a
planar projection in the positive cone of its own two
contacts. Thus both have positive inner product with all
four old rays. In particular neither belongs to the opposite
basis. A common member of the two bases would be the common
normal of x,y and force y into the first basis. Hence the
bases are disjoint. A second edge between them would create
a four-cycle, impossible for distinct real rays. Also u
is the common normal of x,p. It cannot be perpendicular
to another ray in the old plane, since it would be h,
which is not perpendicular to x. The same holds for v,w,z.

At strict inequality in (1), varying R near its minimizing
value and solving (2) continuously for S gives infinitely
many placements. For each fixed x there are at most two
possible y, and conversely. Indeed their respective
quadratic equations from §1 give nonsingular projective
conics, so intersect a fixed perpendicular plane in at
most two rays. For a fixed old direction j we can therefore
avoid x equal or perpendicular to j by discarding only
finitely many placements. For u = x×p perpendicular to j,
with j different from p, we would need x in the plane
of p,j. This again excludes only finitely many placements.
Equality of u with j would require x perpendicular to j.
The same reasoning applies to all remaining slots,
proving the final assertion.
