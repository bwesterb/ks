# Two triples suffice for the last positive case

**Hand proof.** Under the hypotheses of
[064zy](064zy-the-path-with-different-interiors.md),
the last case in [064zy1](064zy1-positive-parameter-on-the-path.md)
requires no computation. Keep the notation there and assume

    T > 0,       Δ > 0,       n ≥ u V.

Then n > u, and g T ≤ 1/4. Use two different applications of
[064zu](064zu-unequal-intervals.md) with the centres in
the order stated. In both tests we prescribe the axis f_C
and the two retained selections.

## 1. When M n T < X

Drop A,D,C. Use the AD table with

    G = (0,1,−u),        N = (L,−b T u,−b T),
    c = (M n−w)/J > 0,   D = (J/Δ)(A+cG).

In particular

    Z−c L g = Δ(X−M n T)/J > 0,        q > 0,

where q = L−R n T > L−R X/M = Δ/M. In orthonormal directions

    A/√Z,       N/√(L Z),       G/√L

the parameters of 064zu are

    n₀ = c√(L/Z),      t₀ = g√(L/Z),      h₀ = Δ/(b√Z).

Thus n₀ t₀ < 1 as required. We show that both lists
in 064zu have only nonpositive slopes. This suffices
since all four endpoint products are then zero.

For a vector Y with N·Y positive, the slopes of its
projections at A,D have the signs of its products with

    G,        I = Z G−c L A

respectively. Both signs are nonpositive for B,E by the
AD table since q > 0.

### Returns from C

Use the following actual projections at C and the axis
already in C⊥.

    B′ = (R,−b,0)/M,        E′ = (R,−b,M b n)/M,       f_C = (b,−1,a).

Their mutual products are R/M, b and b(1+a n), all
positive. They have positive products with N, namely

    R X/M,       R(X−M n T)/M,        b(X−a T),

using a T < 1 < X. Thus the product check in the third
plane holds. Their products with G are respectively

    −b/M,        −b J/M,       −1−a u.

Their products with I are

    −b(Z−c L w)/M,       −b J(Z+L c²)/M,
    −Z(1+a u)−c L(M+a²)T.

All are negative since w < g. This gives the required
signs for the return slopes, including the direct slopes
of f_C in A,D. The two extra entries in 064zu are already
nonpositive. This proves the first case.

## 2. When M n T ≥ X

Drop B,C,D. As shown by hand in
[064zy2 §1](064zy2-three-tests-on-the-path.md), it suffices
to prove

    (M n−u)Q > M λ(1+n u),

where λ = l/b = n+T J/Δ and Q = 1+M n²+R M λ².
Here J > Δ since n > u > w. Thus

    λ > n+T,          (M n−u)T ≥ X−u T = L.

For R ≥ 1 we have

    (M n−u)Q/(M λ) > R(M n−u)λ > L(1+n/T) > 1+n u.

For R < 1 we have Δ = L−R u T > 3/4, M < 2 and

    T/n ≤ M T²/X < 2T²,       T J/n < 2(T²+u T) ≤ 1/2.

Hence λ/n < 5/3 and

    (M n−u)Q/(M λ) > (M n−u)n²/λ > 3 L n/(5 T) > 1+n u.

The last step uses 5T/n+5u T < 10 T²+5u T ≤ 5/2 < 3L.
This proves the second case, completing the positive
parameter exclusion by hand.
