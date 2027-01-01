# The two meeting blockers have acute projected angles

**Hand theorem.** Suppose five independent real rays meet
all required bases except F in an uncolourable system, with
all perpendicularities imposed. If two witness bases intersect,
write A,B for their blockers and C for the third. Orient the
three blockers with all mutual inner products positive by
[064zp](064zp-intersecting-witnesses-force-positive-signs.md).
Then

    (π_A B)·(π_A C) > 0,       (π_B A)·(π_B C) > 0.

Here π_A is orthogonal projection onto A⊥. The inequality
at C is left open. Equivalently, on unit representatives,

    A·B < (A·C)/(B·C) < 1/(A·B).

In the notation of [064q](064q-witness-types.md), the only
remaining pattern with intersecting witnesses is type 10.
Its projected right angles are ABD, BAE and CDE. D,E are
the two selected rays interior to F.

## 1. Coordinates

By the exclusions in 064q neither of the two products in the
theorem is zero. Assume one is negative. By interchanging
A,B and D,E simultaneously let it be the product at B.
Then the product at A is positive, as seen by normalising
the three rays. Use the coordinates of 064zp §1 with t = −T,
m = −n and R = b².

    A = (1,0,0),    B = (1,b,0),     C = (bT,u,1),
    D = (1,0,bn),   E = (1,b,−bz),         b > 0,
    f_A = (0,a,1),  f_B = (b,−1,a),  f_C = (1+a²,b,−ab).

One can take C with positive last coordinate by the spanning
theorem [064zb](064zb-three-blockers-span.md) and a reflection.
Its positive products with A and π_A B give T,u > 0. Put

    T = (a−u)/(1+a²),     g = u+T,          w = u−R T,
    P = 1/(1+R),          p = √P,           K = 1−P,
    L = 1+u²,             Y = u²+R T²,      Z = 1+Y,
    X = (1+u w)/R,        V = 1+R n²,       Q = (1−R n T)/u.

Here a > u. Our negative product at B says **w > 0**, since
A·π_B C = −b P w. We use 4Tg ≤ 1 from
T a²−a+g = 0. From CDE,

    (nY−T) z = X−ng,            (nY−T)(z−g) = Z(1/R−ng),
    Z(1−R n z) = R(n+T)(g−z).                                 (1)

Neither n nor z vanishes by distinctness. If n < 0 then z < 0
and the two columns at A,B in 064zp §2 are nonnegative. They
work by [064zj](064zj-axes-are-free.md), since no axis need be
prescribed when dropping just blockers. Thus n > 0.

The three thresholds are ordered

    T/Y < 1/(R g) < X/g,

since Y−R T g = u w > 0 and R X = 1+u w. The first cannot
be attained by (1), the second would give C perpendicular to E,
and the third z = 0.

## 2. Two-star comparisons

For a blocker and an interior, keep the other three choices
and the blocker's axis of F. Use the two-star test of
[064m §2](064m-five-for-one-miss.md). For A,D the raw columns
of 064zp §3 are

            A           D
    B       0          −n
    C       1/u         Q
    E      −z          −n−z
    f_A     1/a         1/a.

We need products greater than −1 within A and greater than
−V otherwise.

For C,D use the table of 064zp §4. Write R_A,R_B,0,F₀ for
the first column at A,B,E,f_C, and Q,S_B,S_E,F₀ for the
second column. Put M = V+Q². Here are the entries,

    R_A = (Q+u)(n+T)/(Z n),
    R_B = (Q+u−R(n+T))(n+T)/(Z(n+Q)),
    S_B = Q−M/(n+Q),
    S_E = Q−M/(n+Q+z) = (1−R n g)/w,
    F₀  = Q−M/(n(1+a²)+Q+a)
        = (n+T)(1+a²−R a n)/(u(n(1+a²)+Q+a)).

The thresholds are −ρ = −R(n+T)²/Z within the first column
and −V otherwise. In particular with a negative signed
overlap in interchanged coordinates, the sign of the first
column factor changes as well, leaving these thresholds
unchanged. The identities below follow by multiplication,
using u(Q+u−R(n+T)) = R(X−ng). Put

    W = n²(1+u w) + (n−u)T.

Then

    R_A − Q = T u M/(n Z),
    V + R_A S_B = M W / (Z n(n+Q)),
    V + R_A S_E = M (W+z(nL+T)) / (Z n(n+Q+z)),
    ρ + R_A R_B = (n+T)²(1+u w)u M / (n Z²(1+n w)),
    ρ + R_A F₀ = M(n+T)(n(1+a²)+a−u) / (Z n(n(1+a²)+Q+a)).

The comparison for S_B is also valid under interchange of A,B
and D,E with the new parameters of 064zp §1. In that case it
is convenient to write W = n²(1+u w)+(u−n)t with signed t.

## 3. Above the middle threshold, positive z

Suppose 1/(R g) < n < X/g. Thus 0 < z < g and R n z < 1.
Also

    R n T < T(1+u w)/g < 1,
    R n < (1+u w)/g < (1+u a)/g = (1+a²)/a.

Hence 0 < F₀ < Q < R_A and 0 < R_B < R_A.
Within the second column S_B is least since z > 0 and
n(1+a²)+Q+a > n+Q. The only possible negative entries
are in that column. Thus if W > 0 the C,D test passes.

Take W ≤ 0. Then n < u. As 0 < Q < 1/u the A,D columns
pass if z < u and n+z < u V. If z ≥ u then R n u < 1
by R n z < 1, so n+z > u V. We have reduced to

    z ≥ u V−n.

We claim this suffices for dropping **A,D,E together**,
keeping B,C,f_A. In fact

    z > u−n+u n/g = u−n T/g

since R n g > 1. Also

    n² ≤ (u−n)T,         n < (u−n)u g,

where the second follows using T < u/R < u n g.
Consequently

    z−n > (u−n)(1−uT) > n² g > n/R,
    u z−n g > u(u−n)−n T(1+u/g) > 0.

For these use Tg ≤ 1/4 and T(g+u) < 1/2.
Hence n < K z and u z > n g. Apply
[the common slope interval](064zr1-a-common-slope-interval.md).

## 4. Above the middle threshold, negative z

Here n > X/g and d = −z = (n g−X)/(n Y−T) > 0.
The A,B columns on C,D,E are (u,0,1/d) and (p w,−p/n,0)
with overlap p. Thus in a counterexample

    n ≤ P u       or       n d ≤ P.                            (2)

The other possible failure n ≤ P w implies n ≤ P u. If n ≤ P u, then R n T < 1, so 0 < Q < 1/u.
Also d < g/Y since X Y−g T = u w Z/R > 0, and

    n g ≤ P u g < u g−1 < Y.

Here K u g ≥ R n g > 1 and uT < 1. Thus n d < 1.
In the A,D table the only negatives are in D, of magnitude
at most n. The largest positive entry is at most max(1/u,d).
This passes.

We can assume n d ≤ P. Again R n T < 1. Indeed d is increasing
in n, and at n = 1/(R T) > X/g we have d = (1−w T)/u,
so n d > P since (w+K u)T < 1. The A,D comparison works
as above if n < u V.

It remains to consider n ≥ u V. Since R n g > 1,

    u n > R n T > 1−R n u ≥ u/n,

giving n > 1. Put y = R n². Then

    1 < R n g = y(u+T)/n < y/(1+y)+y/2,

so y > 1. Hence u < n/2 and d ≤ P/n = n/(n²+y) < n/2.
Also L < n²+y, giving d L < n. In particular

    W − d(n L+T) = n(n(1+u w)−d L) + (n−u−d)T > 0.

Use C,D. Now R_A > Q > 0, R_B < 0 and S_E < S_B < F₀ < Q.
All denominators are positive, using d < n. The three
comparisons for R_A against S_E, R_B and F₀ in §2 give all
the required strict inequalities.

## 5. Below the middle threshold

Use C,E, that is, C,D in the interchanged coordinates.
The new parameters are

    u′ = p w,    w′ = u/p,    t′ = p g,    g′ = −T/p,
    a′ = −1/(p a),    n′ = p z,     z′ = n/p,     R′ = R.

In particular u′,w′,t′,z′ > 0 and a′,g′ < 0.
If T/Y < n < 1/(R g), then z > g and n′ > t′.
The proof of 064zp §4 applies directly. To see the signs,
Q′ > 0, n′(1+a′²)+a′ > u′ and X′−n′g′ > 0.
Thus 0 < F₀′ < Q′, and both R_B′ and R_A′ are positive
and below Q′. The least possible negative entry is S_B′,
and V′+Q′S_B′ = n′M′/(n′+Q′) > 0.

Finally let 0 < n < T/Y. Write d = −z. Now

    d = (X−ng)/(T−nY) > X/T,      n′ = −p d.
    Q′ = −p q,      q = (R g d−1−R)/w > (1+u g)/T > w.

Here the first strict comparison uses X Y−g T > 0 as
before, and the bound on q is obtained at d = X/T.
In particular n′+Q′ < 0. We also have

    R d > (1+u w)/T > a+(1+R)/a,

since the last difference times a T is w(1+a u).
This gives F₀′ < 0 using the factored formula of §2,
and F₀′ > Q′ since n′(1+a′²)+Q′+a′ < 0.

We have R_A′ < R_B′ < 0. Indeed Q′+u′ < 0, while
u′(Q′+u′−R(n′−t′)) = R(X−T d) < 0. The numerator factor
in R_B′ thus has smaller absolute value, and its denominator
has larger absolute value. Finally

    S_E′ = p(1−R T d)/u < 0,
    S_E′−Q′ = p R(Y d−g)/(u w) > 0,

where Y d > g follows from d > X/T. In particular the
denominator in S_E′ is nonzero, also clear from
n+Q+z = w u M/(R(nY−T)) applied in the new coordinates
with its signed t′ in place of −T.

Now only S_B′ can be positive. Its product with Q′ exceeds
−V′ since n′/(n′+Q′) > 0. Its product with R_A′ also exceeds
−V′ since n′(n′+Q′) > 0 and

    W′ = (n′)²(1+u′ w′)+(u′−n′)t′ > 0.

The first column has no positive entry. This proves the
C,E test and completes the exclusion.
