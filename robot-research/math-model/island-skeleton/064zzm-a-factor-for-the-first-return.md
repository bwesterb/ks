# A factor for the first return

**Hand proof.** In [064zl](064zl-a-return-to-the-first-interior.md),
type 8, use §§1–5 and the first two paragraphs of Case I in §6.
Here we finish both cases without the six large expansions.
The key is to retain the term g in the comparison between
the A,B,C projections, even when g is positive.

## 1. Factoring the comparison

Recall the notation for m,t,u > 0 in that note.

    L = 1+u²,        W = L+mt,        α = t/W,        g = u−t,
    j = α(L+mu),     Z = L(m+t)/m,    Y = m(1+2u²)+tL,
    R₀ = m(mL+t+u³)/Y = m + (g−m) m u²/Y.

We have ut < L and t ≤ u+1/(2+2u) by 064zl §§1,5.
For the test (3) there, put

    D(z) = Z(z−α) − (1+αu)(z−g).

When u > α, this is strictly increasing since Z > L.
Direct substitution gives

    D(R₀) = (m+t)L(mu+L) [m(uL−t) + t(m²u−t)]/(m W Y).            (1)

Also

    R₀ − mL/(1+2u²) = m u³(1+2u²−tu)/[(1+2u²)Y] > 0.             (2)

## 2. Case I, t < u and m ≥ 1

We have u > α and 0 < z ≤ u. As shown in 064zl,
if z ≥ g or z ≥ 1 we only need

    Z(z−α) > (1+αu) max(0,z−g).

Suppose first z ≥ min(m,R₀). If g < m, then
z ≥ R₀ > g. Equation (1) gives D(z) ≥ D(R₀) > 0.
If g ≥ m, then z ≥ m ≥ 1. In this case z,g ≥ 1 > α,
so Z > 1+αu suffices.

Now take z < min(m,R₀). By the C,D and A,D tests as
in 064zl §6 we need only z = u and 1 ≤ m < uL.
Hence u > 27/40. To prove D(u) > 0, write x = t/u.
The following is quadratic in x.

    m W D(u) = A(1−x)² + B x(1−x) + C x²,
    A = m u L²,
    B = u² L [1+(m+u)²],
    C = u [m²u³+2m u⁴−m+u³L].

The last coefficient is positive since m²+L ≥ 2m
and 2u³(1+u) > 1 at and above 27/40. This finishes
Case I.

## 3. Case II, t > u

After the first paragraph of Case II in 064zl §6,

    m > 4/3,        R₀ ≤ z ≤ j < t.

We only need u > 7/10, slightly weaker than the
bound used there. Otherwise (2) gives R₀ > 1 since
2u² < 1, but t ≤ u+1/(2+2u) < 1.

Consequently

    0 < t−u < 5/17 < min(u³, (2/3)u², (7/9)u).

Thus uL > t, m²u > t, and α < t/L < u. Equations
(1),(2) imply

    D(z) ≥ D(R₀) > 0,       u² z > u²m/2 > t−u.

These are precisely the two estimates needed to finish
Case II in 064zl. Indeed g < 0 and D(z) > 0 give the
first line of (3) there. By j < t,

    Z z = L(1+t/m)z > (1+j/m)(z−g).

The last two inequalities of (3) follow from z ≤ j and
Z z > z−g. This completes the proof.
