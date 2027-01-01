# No cycle with one interior used twice

**Hand theorem.** Type 12 of [064q](064q-witness-types.md)
is impossible. Suppose five pairwise nonorthogonal rays
A,B,C,D,E meet every listed basis except F in real dimension
three with all perpendicularities imposed. If A,B,C block
different axes of F, D,E block none, and we have the
projected right angles

    ABD,       BCD,       CAE,

the system is colourable. As usual ABD means π_A B ⟂ π_A D
for perpendicular projection onto A⊥. There is no order
bound or requirement that bases realizing the right angles
be listed.

In fact the whole cycle of arrows A to B to C to A is
impossible in an obstruction when each arrow uses one of
two interiors. If all three use the same one, use the
strict descent of 064q for type 11. Otherwise relabel
cyclically and use the theorem here.

## 1. Remaining signs

By [064zz](064zz-the-cycle-forces-a-negative-product.md)
the only case left is (A·B)(B·C)(C·A) < 0. Take the
coordinates there with b,u positive,

    A = (1,0,0),    B = (1,b,0),    C = (−b d,u,1),
    f_A = (0,a,1),  f_B = (b,−1,a), f_C = (1+a²,b,−ab),
    D = (1,0,b n),  E = l C + (0,−1,u),
    R = b²,  P = 1/(1+R),  K = R P,
    d = (u−a)/(1+a²),    g = u−d,     w = u+R d,    n = P w.

The condition (−d)g < 0 gives 0 < d < u. Thus
0 < d < n < u < w, n−d = P g, ρ = u−n = K g.
The scalar l is nonzero and finite. Write

    L = 1+u²,       Z = L+R d²,     Δ = 1+u w,
    q = 1+R n d,   U = u²+q,       V = 1+R n²,   J = 1+n w.

In particular q < V, Z < Δ, U > Z. For fixed u,d
the equation for a has two roots. Denote the positive
one by α, and write the negative one as −1/m. Thus

    g = α(1+α d),     m = d/(1+α d) = (u−α)/(1+α u),
    H = 1+α d = g/α = (1+α u)/(1+α²),    m < d.

## 2. Dropping A,B,C

Use [064zj](064zj-axes-are-free.md) to keep just D,E.
This works for

    −m ≤ l ≤ 1/g.                                                (1)

For l > 1/g it also works subject to just two checks,

    u w > (J/Z)(g l−1),
    L + K(g l−1)(1−d Δ l/Z) > 0.                               (2)

To verify these statements use
[064zf](064zf-three-projections-suffice.md) and the formulas
of [064zx §4](064zx-the-cycle-obtuse-at-the-second-blocker.md)
with T = −d. For l ≥ −m > −u the same common normals
(b,−1,w), (0,−1,u), (0,0,1) have positive mutual products
and positive products with D,E. With X = π_A E, Y = π_B E,
W = π_C D, the three further tests are

    1+u w+(w−u)l > 0,    P+u²+ρ l > 0,    w−g/Z > 0.

Each holds. As in 064zx we need only six more products.

* X·Y is positive by P(1−u l)(1−w l)+(l+u)² for negative
  l, and by the positive coefficients in 064zx for positive l.
* X·W / b = n u + d(U/Z)l is positive since
  n−d U/Z = P L g/Z > 0.
* Y·π_A W / (b P) = u(w−K g/Z)+(w−g(1+n u)/Z)l is
  increasing since Z > 1+n u and w > g. At −u it equals
  u g(P+n u)/Z > 0.
* Y·W / (b P) = u w−(J/Z)(g l−1) is positive by (1)
  or (2).
* X·π_B W / b = X·W / b + P(J/Z)(1−u l) is positive
  for negative l. For positive l it exceeds Y·W / b
  by d l(U−P J)/Z > 0 since P J = P+n².
* X·π_C Y = L+K(g l−1)(1−d Δ l/Z). This is positive
  by (2), or for 0 < g l ≤ 1 by L > K. For −m ≤ l < 0
  use d Δ < u Z and (1+g m)(1+u m) = L/(1+α²).

This proves the claims.

## 3. Two simple changes and the negative root

In each two-star test we prescribe the axis of the
dropped blocker and keep the three remaining selections.
Set

    l_A = (V+n u)/(K g J),       l_B = (1+a u)/(w−a).

For A,D use [064zx §2](064zx-the-cycle-obtuse-at-the-second-blocker.md).
The raw slopes are

              A                  D
    B         0                 −n
    C         1/u                q/u
    E        (l+u)/(u l−1)      (q l+u)/(u l−1)
    f_A       1/a                1/a.

Products must exceed −1 within A and −V otherwise.

* For a = −1/m and l < 0 the entries are in (−u,1/u]
  and (−u,q/u] respectively. Since q < V this works.
* For a = α, α V > n and l < −m this also works. The
  only extra positive value to check is 1/α. The entries
  of E exceed −α since (u−α)/(1+α u) = m, and n < α V.
* For a = α, α V > n and l > 1/g the only negative
  value is −n. The test works if l > l_A. Indeed the
  larger E entry is in D, and u V−n q = K g J > 0.

For B,D use [064zz §2](064zz-the-cycle-forces-a-negative-product.md)
with r there replaced by −ρ. The raw slopes are

                 B                       D
    A           1/n                     −n
    C            0                       ρ
    E          −Δ/(J l+ρ)        (ρ J l−V−n u)/(J l+ρ)
    f_B         h/P                      h,

    h = (1+a n)/(w−a).

Products must exceed −1/P within B, −V within D and
−V/P across. For l > 1/u the E entries lie in (−w,0)
and (−n,ρ) since l > 1/w. Also n ρ = V−q < V.

* For a = −1/m we have −n < h < 0, so these bounds
  suffice. This finishes the negative root together
  with (1) and the first A,D test.
* For a = α, R n > a and l > 1/g the test works if
  l > l_B. Indeed h > 0, n h < V by
  V(w−a)−n(1+a n) = (R n−a)J, and h Δ < J l+ρ
  by h Δ−ρ = J l_B.

Henceforth a = α. We treat l < −m and l > 1/g separately.

## 4. Negative l outside (1)

Suppose l = −p < −m. We can assume a V ≤ n by §3.
Thus a < n, R n a ≤ 1−a/n and
δ = 1+a²−R n a > a/n.

For C,E the table from 064zx §2 is

             C               E
    A        0              −d/l
    B        Z/Δ             (Z+L g/l)/Δ
    D       −u n Z/U         (−u n Z+L P g/l)/U
    f_C      H               H.

Products must exceed −Z/R within C and −(Z+L/l²)/R
otherwise. The largest entry in each column is H since
d/p < d/m = H and Z/Δ < 1. Within C the test is
f_C·π_C D = δ > 0. For the other products it suffices
to check f_C with B,D in E. Indeed the two H entries
are identical. All signs here agree with the products
of the projected representatives, since the common normal
(L,b d u,b d) has positive product with all four rays.

Multiplication by |E|² gives the two expressions

    (1+a²+R)(Z p²+L) − R(1+a u)(1+g p),
    δ(Z p²+L) + R(1+a u)(n u−P g p).

Both are positive by negative discriminants. To see the
first, the constant term exceeds (1+a²)L and the square
of the linear coefficient is at most R²(1+a²)L g².
Use R g² = R a² H² < L ≤ Z, since R a² < R n a < 1
and (1+a²)H² ≤ L. For the second use

    K² g²(1+a u)² ≤ K² a u L(1+a u)
                 < 4(a/n) Z R n u(1+a u),

where g < u, H(1+a u) ≤ L and K² < R.

## 5. Positive l outside (1)

Suppose l > 1/g. We first record a sufficient condition
from the same C,E table. Provided

    δ > 0,       R a d H² < Z,                                  (4)

the test works whenever

    c(l) = Z J l² − K u w Z g l + U Δ > 0.                      (5)

Indeed the positive extremes come from H and B in E.
The negative extremes come from D in C and A in E.
Here D in E is bounded above by B in E since U−P Δ = K Z.
Within C we have δ > 0 as before. Against A in E the
entry H is safe by R H d < Z/g < Z l, and B in E is
safe by

    |E|² A·π_E B = Z l²+L+R d l(g l−1) > 0.

For B in E against D in C, the product test is exactly
(5), by U Δ−R u n Z = L J.

### If R n a ≤ 1

Then (4) holds since d < n and H² ≤ L. Also (5) holds
for all l by negative discriminant. Indeed

    K u w g = R n a u H ≤ u H,       H² < 4 J.

For the latter bound, if P ≥ 1/4 use J ≥ P L and
H² < L. Otherwise R > 3, giving H < 1+1/R < 4/3.
Thus (K u w g)² < 4 J U Δ/Z by U > Z, Δ > u².

### If R n a > 1

Now a V > n, so by §3 assume l ≤ l_A. In particular

    K(g l−1) ≤ (P+n u)/J = P Δ/J < 1.                          (6)

The first test of (2) follows since
R u w Z > Z/P > Δ, using R n a > 1 and w = n/P.
For the second test it suffices by (6) to have

    d Δ l < L Z.                                                 (7)

If R n > a, assume l ≤ l_B by §3. Since
w−a = d(1+a²+R), this gives

    d Δ l ≤ (1+a u) Δ/(1+a²+R) < L Z

by 1+a u < L and Δ < (1+R)Z.

If R n ≤ a, then a > 1. Both parts of (4) hold since
R a d < a² and a² H² = g² < Z. By (5) we may assume

    l < K u w g/J < R g,

where the last inequality uses J > P u w. But R n ≤ a
reads K(u+R d) ≤ u−(1+a²)d, hence

    R d (1+a²+K R) ≤ K u.

In particular R d < u/2 and Δ < 2 Z. Thus
d Δ l < R d g Δ < u g Z < L Z, proving (7) again.
This finishes the last case.
