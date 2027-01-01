# Both parameters negative on the path

This finishes [064zzf](064zzf-negative-parameter-on-the-path.md).
Keep its notation and assume T = −d < 0 and g < 0. Put

    v = −g = d−u,       m = −1/a.

We have m > u, v = (m−u)/(1+m²), u < d < m,
d v ≤ 1/4, m v < 1 and v ≤ 1/2. In particular

    X = 1−u v > 3/4,     Z = Δ+R d v > Δ,
    w = u+R d > M u,     L ≥ d²+1/2.

Here v is a scalar, unrelated to any ray. We give
the argument separately for positive and negative n.

## 1. Positive n

If j ≥ 0 use CE by 064zzf §2. Suppose j < 0. Then

    0 < n < K d/L < d < m,      z > 0,       t > n.

Indeed K d/L < P w. Also h,e,J,q are positive.
In CE the only entries below −n can come from D,
whose second entry is −t. We have

    α_A < α_B = P/n,       α_f = β_f < P/n,
    β_A = (u−n−R n² v)/e < u,     u t < 1.

The first line follows from
α_B−α_A = P W/(n e) and α_B−α_f = −P a W/(n k).
Thus CE works unless

    t ≥ M n V.                                                   (1)

### The CD test bounds z

In CD,

    n < F < β_A < α_A,        β_E < β_B < n.

Use the formulas of 064zzf §1 and
β_B−β_E = n(1−n/t). Thus the first column passes by
064zzf and it suffices to check β_E with α_A.
Failure requires

    n+W/z ≥ t+K W/t.

Since n ≤ t/M by (1), we get

    z ≤ t W/(K(t²+W)) ≤ √W/(2 K).                              (2)

### The AD test bounds R

Use AD with c = −z/J = −p. We have p > 0.
The largest entry is α_C = Z/Δ > 1 since
α_f = β_f = m v < 1, β_C = (Z−p L v)/Δ < α_C,
β_B = −d p and

    β_E = −(n u Z+p L(d−n))/q < 0.

The negative entry α_E passes against α_C even within
the first column by q Δ−R n u Z = L(Δ+R n v) > 0.
Also β_E > β_B since j < 0. Failure therefore requires

    R d Z p ≥ Δ(Z+L p²),      (R d)² Z ≥ 4 L Δ²,                (3)

the latter by AM–GM. It follows that **R > 3**. Indeed
(R d/Δ)² Z increases with R. At R = 3 put x = u d,
so d² ≤ x+1/4, Δ = L+3x and Z ≤ Δ+3/4. We have

    9(x+1/4)(Δ+3/4) < 4 Δ² ≤ 4 L Δ².

For the first inequality divide by Δ², use Δ ≥ 1+3x,
then expand. The difference of the numerators at 1+3x
is 1/16 + 3x/2 + 9x².

### The bounds disagree

Write y = M n, so W = 1+P y², V = 1+K P y².
The identity z X = M D₀−v Δ gives t = K(v+X z/Δ).
By (1), (2) and v ≤ 1/2,

    y + K P y³ ≤ t ≤ (K+√W)/2 ≤ (K+1)/2 + P y²/4.

Thus y ≤ (K+1)/2, whether K y ≥ 1/4 or K y < 1/4,
since K > 3/4. Hence W < 1+P < 5/4 and

    p < z < 9/(16 K) ≤ 3/4,
    R d < w = z+y < (K+1)/2 + 9/(16 K) ≤ 13/8.

The last expression decreases on [3/4,1].
Now Z/Δ = 1+R d v/Δ < 2. The first inequality of
(3) implies

    1+p²/2 < Δ(1+L p²/Z) ≤ R d p < (13/8)p.

This is impossible for 0 < p ≤ 3/4.

## 2. Negative n

Write p = −n > 0. Here t,z,h,D₀ > 0. Use CD.
By 064zzf §1 we have F = P k/h and

    β_B < n < F < β_A < α_A = e/z.

Here n < F uses a < 0. Also β_B < β_E < 0.
Thus if e < 0 the table works. Assume e > 0.
In particular p < 1/w, J = 1−M u p > 0 and
q = L−R d p > 0.

The maximum is α_A and the minimum is β_B, with
the first column already checked in 064zzf §1.
Testing these extremes gives

    P+R W/(M² t²) + α_A β_B = P W(w t²+K z−e t)/(z t²).

Failure requires

    w t²+K z ≤ (1−p w)t,       2√K w < 1.                      (4)

The second inequality uses z > w and AM–GM. Now
t−R p = R d J/Δ > 0 and K z = K w+R p. Thus

    t²+p t+K ≤ R d J/(w Δ) < R d/(w Δ) < X².

For the last inequality use

    1−R d/(w Δ) = u(w+1/w)/Δ > 2u v > 1−X²,

since 2v Δ ≤ 1+w/2 < w+1/w. It follows that

    R p < t < √P X,      R(d+p) ≤ t Δ/X < √P Δ.                (5)

We also have q > L/2. If R ≥ 1 then
p w < √(P/R)/(2√K) = 1/(2R) by (4),(5).
If R < 1 then R p² < p t < P by (4) and the bound
on t²+p t+K. Thus R d p < √K d < L/2 by L ≥ d²+1/2.

### Return to AD

Here c = −z/J < 0 and j < 0. The largest entry is
α_C = Z/Δ. Indeed α_E = p u Z/q < Z/Δ since
q−p u Δ = L(1−w p) > 0, β_C < α_C and m v < 1.
The smallest is β_E < β_B < 0 since n,j are negative
and β_C = β_B+Z/J. It satisfies

    |β_E| = (|c| L(d+p)−p u Z)/q < |c| L(d+p)/q.

Now Z < M L and (5) give

    R(d+p)√(L Z) < L Δ < 2 q Δ.

Using Z+L c² ≥ 2 |c|√(L Z) proves the stronger bound
R α_C |β_E| < Z+L c². The first column is nonnegative,
so AD works. This completes the proof.
