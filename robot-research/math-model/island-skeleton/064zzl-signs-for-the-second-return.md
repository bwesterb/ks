# Hand bounds for the second return

This removes the remaining polynomial checks in
[064zn](064zn-a-return-to-the-second-interior.md), type 9.
Use [064zzj](064zzj-a-single-interval-for-the-second-return.md)
in §6 there. Thus the negative-u part of §2 is unnecessary.
The estimates below replace checks 1,2 and 4–8 of §8.
We change the cutoff in §7 from u = 6/5 to u² = 3/2.

## 1. Positive u in §2

We need the strict positivity of

    Δ = U(M−P/z)z − ρ(M w+(P/z)h).

Here M² > L = 1+u², z = M+u, w = u+L/M and
0 < 2t ≤ u+√L. Recall that P = Mt/(L+Mt), K = 1−P,
H = PU = 1+Kz², ρ = 1+M/t. By assumption z ≥ H w.
Since z w > L+uz > 1, we obtain

    P z² ≥ z w,          M²−L = M(z−w) ≥ K z²(1+uz).

The first follows by multiplying z ≥ H w by z.
Also L z w > 2t², since

    L+uz > L+u²+u√L > (u+√L)²/2.

Consequently K z² ≥ L z w/(Mt) > 2t/M.

Now U/ρ = 1+(1+uz)²/[M(M+t)] and Ph < M < z.
Dividing by ρ gives

    Δ/ρ = M²−L + z(1+uz)²/(M+t) − Ht/(M+t) − Ph/z
        > K z² + M/(M+t) − (1+Kz²)t/(M+t) − 1
        = (K z² M−2t)/(M+t) > 0.

## 2. Lower bound on y in §7

Here T > 0, R = y+u, L = 1+u², P = RT/(L+RT),
K = 1−P, U = 1+L(1+y²)/(RT), H₀ = L/T+u,
ρ = 1+R/T, Z = L(1+T/R). Use the proof in 064zn
until, for u ≥ 1 and y > 2u, it gives

    1 ≤ Pu(y−Ku),       T ≤ 5u/(20u²+4).

Set x = u² and y₀ = 2u+3/(2u). The right side in the
first inequality increases in y,T. At y = y₀ and the
upper bound on T it falls short of one by

    (800x⁴+1200x³+1508x²+456x+23)/[2(40x²+78x+23)²].

Indeed substitute RT = (30x+15)/(40x+8) into
1−P(x+3/2+Px). Hence y > y₀.

## 3. When 1 ≤ x ≤ 3/2

We claim C,E work throughout 0 < n ≤ Pu. As in 064zn §7
the largest positive C entry, evaluated at this endpoint,
is (R+T)x/(L+yT). This is strictly less than y since
y > u³ and y > u. We must also show

    (R+T)x(L+uT) < (L+yT)[T+L(1+y²)/R].                          (1)

First, L(1+y²) > x R². Indeed L(1+y²) = R²+(uy−1)²,
and (uy−1)/R increases in y. At y₀, multiplying
(uy₀−1)²−(x−1)(u+y₀)² by 4x gives

    −20x³ + 8x² + 28x + 9,

decreasing for x ≥ 1 and positive at 3/2. For (1)
retain the factor L+yT. With the new lower bound on
the right, right minus left exceeds

    T[L(1−x) + x R(y−u) + T(y−u³)] > 0,

since L(1−x) = 1−x² and x R(y−u) > 3x².
This supplies the product comparison also on the
original shorter range.

## 4. When x ≥ 3/2

We show the transition from C,E to A,B,C occurs with
strict overlap. In the notation of 064zn §7 it is enough
to prove

    n₀ = (ZP+RT)/(Zy−R) < n₁ = RU/(U+ρuH₀).

Indeed n₁ < n₂ = Ry/(y+ρu), since U−yH₀ = (1−uy)/P < 0.
The denominator Zy−R is positive since y > 2u.
Substituting the formulas of §2, dividing
Zy−R−(ZP+RT)/n₁ by u(1+T/R), we need

    uy−1 > KT/u + [1+Z/(L+RT)] R²(L+uT)/[RT+L(1+y²)].             (2)

The right side is strictly smaller than

    1/(4x) + 2R²/(1+y²).

To see this use T < 1/(4u). The product
(1+Z/(L+RT))(1+uT/L) is less than two. Subtracting
two and dividing by RT/(L+RT) gives

    2u/R + L/R² + (uT/L)(1+L/R²) − 1 < 0,

since R > 3u, L/R² < 5/27 and uT/L < 1/10.

It remains to compare at y₀ as R²/(1+y²) decreases for
uy > 1. Put s = x−3/2 ≥ 0. Directly,

    uy₀−1 − 1/(4x) − 2(u+y₀)²/(1+y₀²)
      = (s+2)(64s³+240s²+224s+3)/[(2s+3)(16s²+76s+87)] > 0.

This proves (2). If C,E fail, we now have n ≥ n₁ > n₀.
Use the final A,B,C argument in 064zn §7 unchanged.
