# Four remaining configurations for the arc theorem

These are the elementary estimates for D15, N23, N34 and N45
in [101t](101t-four-bases-and-a-prescribed-arc.md). Keep its
notation. In D15, N23 and N45 the first cause U occurs in exactly
two subsequent inequalities. Move it to the boundary of K(A,B)
as in 101t §2. Choose perpendicular unit vectors e,f in the plane
normal to U so that the slopes of A,B at U are a e,b f. Then

    a²+b²+a²b² = s < 20/9,       d = ab < 4/5.                    (1)

Throughout, W and X are assumed perpendicular.

## 1. D15

Here V belongs to K(A,B), W to K(A,U), X to K(U,V).
In the plane at U write V's slope as r(c e+h f), with
r ≥ 0 and c²+h² = 1. By (2) of 101t we need ar(2−c) ≥ 3.
Expanding the inequality for V gives

    (1+arc)(1+brh) ≥ 1+r²,      r(1−dch) ≤ ac+bh,

since r cannot be zero. Thus

    3 ≤ a² c(2−c) + 2d h(1+c).

Put z = 1−c. We have

    2h(1+c) ≤ 2√(z(2−z)³) ≤ √5 (8+6z)/9.

For the last inequality the difference of the squares multiplied
by 81 is 4(3z−1)²(9z²−48z+80), nonnegative. Hence

    3 ≤ a²(1−z²) + d √5 (8+6z)/9
      ≤ a² + 2d + 5b²/9,

by completing the square in z. But 2d ≤ 2/3 + 3d²/2, so the
last expression is at most

    s + 2/3 + d²/2 − 4b²/9 < 3.

Indeed d² < 2/9 + 8b²/9 follows from
d² ≤ b²(20/9−b²)/(1+b²) and 2−10b²+17b⁴ > 0.

## 2. N23

Here V belongs to K(A,U), W to K(B,U), X to K(A,V).
At pole A, X comes from U in two steps. The slope of U at A
has length a and direction e₀, with e₀ perpendicular to f.
If a = 0 choose e₀ = −e.
After suppressing normalisation,

    X = A + a l (u e₀ + v f),     u²+v² = 1,    0 ≤ l ≤ (1+u)/2,

by the two-step bound in 101t §4. Returning to pole U gives
the slope of X as m e+n f where

    D = 1 + a² l u,    m = a(1−l u)/D,    n = a√(1+a²) l v/D.

Indeed A = (U+a e)/√(1+a²) and e₀ = (a U−e)/√(1+a²).
Also l u ≥ −1/8, so D > 0.

The slope of W is in the disk of diameter from 0 to b f.
Perpendicularity gives a dot product of slopes equal to −1.
Minimising over the disk requires b(√(m²+n²)−n) ≥ 2. Thus

    b²m²/4 + b|n| ≥ 1.                                         (2)

To contradict this, write x = a² and H = ab√(1+x), so that
H² = x(s−x) and H ≤ 10/9. If u ≥ 0 then D ≥ 1, and
l |v| ≤ 3√3/8 < 2/3 by maximising (1+u)√(1−u²)/2.
The left side of (2) is at most 4/25 + 20/27 < 1.

If u < 0, use l ≤ 1/2, 1−l u ≤ 9/8 and D ≥ (8−x)/8.
We have

    H/(8−x) < 1/6,       ab/(8−x) < 1/8.

The first follows from (8−x)²−36x(20/9−x) = 37x²−96x+64 > 0.
For the second, divide the first by √(1+x) if x ≥ 1, and use
ab < 4/5 otherwise. The left side of (2) is therefore below

    81/256 + 2/3 < 1.

## 3. N34 and N45

In both cases W,X are outputs from two pairs sharing V.
Call the other causes C,D. At pole C write T,Z for the slopes
of V,D with

    x = |T|²,       z = |Z|²,       h = T·Z.

We have 1+h > 0 since V·D > 0. At pole V the slopes of C,D
have squared lengths x and (1+x)(1+z)/(1+h)²−1. Their dot product
is (x−h)/(1+h). Thus (2) of 101t requires

    4x ((1+x)(1+z)−(1+h)²) ≥ (3+x+2h)²,

where 3+x+2h is positive. Rearranging and dividing by 1+x gives

    (3+4z)x − 12h − 4h² ≥ 9.                                  (3)

**N34.** Here C = A and D = B. The two steps from B at pole A
give z = s, x = s l² and h = s l u for 0 ≤ l ≤ (1+u)/2.
Since h > −1, the left side in (3) is largest at the smallest
allowed h. Substituting u = 2l−1 bounds it by

    s (12l−21l²) + 16s² l³(1−l)
        ≤ s (12l−(21−4s)l²)
        ≤ 36s/(21−4s) < 9.

**N45.** Here C = U and D = B. Use (1). The slope of V at U
is in the disk of diameter from 0 to a e, while Z = b f. Thus
z = b², x = a² c² and h ≥ −ab c√(1−c²) for some 0 ≤ c ≤ 1.
The left side of (3) is at most

    (3+4b²)a² c² + 12ab c√(1−c²)
        ≤ (3a²+8a²b²)c² + 9(1−c²).

This is below 9 for c positive. Indeed (3a²+8a²b²−9)(1+a²)
is at most −5a⁴+(106/9)a²−9 < 0 by (1). For c zero the
original expression vanishes. This finishes all four estimates.
