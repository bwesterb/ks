# The cycle cannot be obtuse at the second blocker

**Hand theorem.** In type 12 of [064q](064q-witness-types.md),
write the projected right angles as ABD, BCD, CAE.
Suppose A,B,C are oriented to have positive mutual products.
Then **the projected angle at A must be obtuse**. There is
no size bound. The hypotheses are real rays, all
perpendicularities and a list of required bases, with five
independent selections meeting all but one in an uncolourable
system.

By [064zv](064zv-the-cycle-with-two-acute-angles.md) the only
case to exclude has an acute angle at A and an obtuse angle
at B. Right angles are excluded by 064q. Two obtuse angles
are impossible since each would force the opposite overlap
to be the unique smallest for unit vectors. We try two changes
of two selections each. Failure of both makes the three
blockers removable together.

## 1. Coordinates

As in 064zv, take

    A = (1,0,0),    B = (1,b,0),    C = (bT,u,1),
    f_A = (0,a,1),  f_B = (b,−1,a), f_C = (1+a²,b,−ab),
    D = (1,0,b n),  E = l C + (0,−1,u),
    R = b²,  P = 1/(1+R),  K = R P,
    T = (a−u)/(1+a²),  g = u+T,  w = u−R T,  n = P w.

Here the f's are the axes of the missed basis. In particular
b,T,u are positive and w > 0 exactly because the projected
product at B is −b P w. We have a > g > u > w > 0,
n+T = P g, u−n = K g and 0 < T g ≤ 1/4 by
g = a(1−aT). Also l is finite and nonzero. Put

    L = 1+u²,       Z = L+R T²,     Δ = 1+u w,
    q = 1−R n T,   U = u²+q,       V = 1+R n²,   J = 1+n w.

All are positive since R n T = K w T < 1/4.

## 2. Two changes

First drop A,D, keeping B,C,E and prescribing f_A.
As in 064zv §2 the raw slopes are

            A           D
    B       0          −n
    C       1/u         q/u
    E      −r          −r′
    f_A     1/a         1/a,

    r = (l+u)/(1−u l),        r′ = (q l+u)/(1−u l).

Products must exceed −1 within A and −V otherwise by
[064m §2](064m-five-for-one-miss.md). For l < 0 all
entries are in (−u,1/u]. For l > 1/u the only negative
entry is −n and the largest entry is −r. Thus failure
requires

    0 < l ≤ (V+n u)/(V u−n).                                  (1)

This includes l = 1/u, where this test is unavailable.

Next drop C,E, retaining A,B,D and prescribing f_C.
Use H = (L,−b T u,−b T) as common normal and the transverse
vectors (0,1,−u) and (0,1,−u) + L C/(l Z). After removing
column factors b/√Z and b/√(Z+L/l²), the table is

            C               E
    A       0               T/l
    B       Z/Δ             (Z+L g/l)/Δ
    D      −u n Z/U         (−u n Z+L P g/l)/U
    f_C     g/a             g/a.

Products must exceed −Z/R within C and −(Z+L/l²)/R
otherwise. The minimum occurs at D in C. The maximum in
each column occurs at B, by

    Z ≥ Δ,       L g−T Δ = u Z,       U−P Δ = K Z.

Within C we are safe since U Δ−R u n Z = L J > 0.
Testing the overall extremes now gives the following
necessary condition for failure,

    Z J l² − K u w Z g l + U Δ ≤ 0.                            (2)

## 3. What simultaneous failure costs

We show that (1) and (2) force

    1 < g l < u w,       K u w > 1.                            (3)

Introduce dimensionless variables

    x = u w,  m = P x,  y = n w,  z = g l,  t = T g,  s = w/g.

Here 0 < s < 1 and t ≤ 1/4. From (2) and the identity
for U Δ we get

    K x(z−1) ≥ J(L/Z + z²/g²).

In particular z > 1. Use Z−L = K(1−s)t ≤ 1/4,
Z = J+K g² > g², J > P g² and J = 1+m−K s t.
The assertion Z > g² follows from Z = 1+g²−(1+s)t.
We obtain

    K x(z−1) > J + P(z²−1/4) ≥ 3/4 + m + P z².
    K x z > 3/4 + x + P z²,     K² x² > 4P(3/4+x).            (4)

On the other hand (1) gives

    K(z−1) ≤ (P+m+K y T/g)/(1+y u/g),
    y u/g = m−s t u/g,     y T/g = P s² t.                   (5)

Indeed V u−n = K(g+y u). The right side in (5) is at
most P(5/4+x)/(3/4+m).

If x ≤ 5/2, then z > 13/10 by (4). In particular
z² > 3x/5. Combining (4) and (5) gives

    m(5/4+x) > (3/4+m)(3/4+8m/5).

This is impossible. After division by m the right hand side
is at least (3/4)(1+√(8/5))² > 15/4 by AM–GM.
Thus x > 5/2.

If K ≤ 1/2, (4) gives z < K x/P ≤ x and K x > 1.
For K > 1/2, we already have K x > 1 and (5) gives
z ≤ 1+1/K, since K y T/g + s t u/g ≤ (1+K P)/4 < K.
Hence z < 3. When x ≤ 3 the last inequality in (4)
gives K² > 5P/3, hence K > 2/3 and z < 5/2.
This proves (3) in all cases.

## 4. Change the three blockers

Drop A,B,C keeping just D,E by
[064zj](064zj-axes-are-free.md). We check the short words
of [064zf](064zf-three-projections-suffice.md), as in 064zv §4.
The three common normals

    H₁ = (b,−1,w),       H₂ = (0,−1,u),       H₃ = (0,0,1)

have all products positive. The projections of D at A,B
are positive multiples of H₃,H₁, and π_C E = H₂.
The remaining projections are

    X = π_A E  = (0,u l−1,l+u),
    Y = π_B E  = (bP(1−w l),−P(1−w l),l+u),
    W = π_C D  = (η,−b P g u/Z,b(n−P g/Z)),

    η = U/Z < 1,           h = J/Z.

By (3),

    s Z = m + K x + s(1−w T) > 1+m > J.

Thus h < s and w Z > g(1+n u). All products of D,E with
the Hᵢ are positive, as are the products of X,Y,W with the
Hᵢ. For the latter only the normal opposite the projection
plane needs checking. Use

    X·H₁ = 1+x−(u−w)l > 0,
    Y·H₂ = P+u²+(u−n)l > 0,        W·H₃ = b P(w−g/Z) > 0.

As in 064zv, words with an endpoint projecting to a common
normal now pass by the invariant cone of
[064zd](064zd-three-stars-by-inner-products.md). The remaining
six products are positive. First,

    X·Y     = P+u² + K(T+2u)l + (1+P u w)l²,
    X·π_C Y = P+u² + K(R T³+2R T² u+u L)l/Z + K T g Δ l²/Z,
    Y·π_A W / (b P) = u(w−K g/Z) + (w−g(1+n u)/Z)l.

Finally

    X·W / (b P)     = x−(1−s)η z,
    Y·W / (b P)     = x−h(z−1),
    X·π_B W / (b P) = x−(1−s)η z−h(u l−1).

Each exceeds x−z > 0 since η < 1, h < s and u l < z.
This proves the theorem.
