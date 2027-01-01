# Intersecting witnesses force positive signs

**Hand theorem.** Suppose five independent real rays meet
all required bases except F in an uncolourable system.
Use all perpendicular pairs. If two witness bases of
[064q](064q-witness-types.md) meet, then the three blockers
A,B,C can be oriented so that **all their mutual inner
products are positive**.

By the exclusions in 064q the only remaining type with an
intersection is type 10, with projected right angles

    ABD,      BAE,      CDE.

Here D,E are the two interior selections. We rule out this
type when (A·B)(B·C)(C·A) < 0, without any size restriction.
Only two-star tests are required.

## 1. Parameters

Use [064zl §1](064zl-a-return-to-the-first-interior.md)
with CDE in place of CAD. The blockers span by
[064zb](064zb-three-blockers-span.md). Write

    A = (1,0,0),    B = (1,b,0),     C = (−bt,u,1),
    D = (1,0,−bm),  E = (1,b,−bz),         b > 0,
    f_A = (0,a,1),  f_B = (b,−1,a),  f_C = (1+a²,b,−ab),
    t = (u−a)/(1+a²),     g = u−t,        L = 1+u².

Here f_A,f_B,f_C are the three axes of F. Since A·C = −bt
and B·C = bg, the negative product hypothesis lets us
choose signs so that **u > t > 0**. Put

    p = 1/√(1+b²),        P = p²,          K = 1−P,
    w = u+b²t,            j = Pw = Pu+Kt,
    Y = u²+b²t²,          Z = 1+Y,         X = L/b²+ut.

Thus u > j > t. Expanding (C·C)(D·E) = (C·D)(C·E)
gives

    (t−mY) z = X + m g.                                          (1)

The simultaneous interchange of A,B and D,E replaces
the parameters by

    u′ = j/p,     t′ = p g,    g′ = t/p,    a′ = −1/(p a),
    m′ = −p z,    z′ = −m/p,

with b unchanged. Indeed use the new orthonormal frame
pB, p(b,−1,0), (0,0,−1) and rescale C to last coordinate
one. In particular u′ > t′ > 0.

As before, when dropping two blockers we can ignore F by
[064zj](064zj-axes-are-free.md). For one blocker and one
interior prescribe its axis and keep the other three choices.

## 2. First two-star tests

Use [064m §2](064m-five-for-one-miss.md). For A,B the
two columns on C,D,E are (u,0,−1/z) and (j/p,p/m,0)
with overlap p. Thus in a counterexample

    max(u/z, j/z, P/(mz), −j/m, −Pu/m) ≥ 1.

In particular m > 0 and z < 0 are impossible.
If m,z have the same sign, interchange if needed so
both are positive. Then (1) gives

    z > X/t = u+M,       M = L/(b²t),
    m z ≤ P.

Use B,E. Put H = 1+K z² and h = (1+K g z)/j.
The raw columns with factors p and p/√H are

            B            E
    A       0           −z
    C       1/j          h
    D       m/P          m/P−z
    f_B    −a           −a.

These follow from [064zl §3](064zl-a-return-to-the-first-interior.md).
The raw products must exceed −1/P within B and −H/P
otherwise.

When a > 0 we have a < u < z, Pa < j and m a < 1,
so B alone passes. Otherwise it is nonnegative. All
negative magnitudes are at most z. For positive entries
use m z ≤ P, h > 1/j and

    H j − P z(1+K g z) = K t (1+z² − M(z−u)/L) > 0.

If a < 0 also use t|a| < L, since
L(1+a²) − (u+|a|)|a| = 1+u²+u²a²−u|a| > 0.
Thus P z|a| < K M z < H. This proves the B,E test.

## 3. Opposite signs

Now m = −n < 0 and z > 0. Equation (1) gives

    (t+nY) z = X−ng,        (t+nY)(z−g) = Z(1/b²−ng).

In particular n ≠ t and z ≠ g since C is nonorthogonal
to D and E. Define

    Q = (1+b² n t)/u,       V = 1+b² n².

The raw A,D columns with factors 1 and 1/√V are

            A           D
    B       0          −n
    C       1/u         Q
    E      −z          −n−z
    f_A     1/a         1/a.

We will use two comparisons

    Q(n+z) < V      iff     z < g,
    h(n+Pz) < H     iff     n < t.                                (2)

The first follows from

    Q(n+z) − V = (Q+n+z)(1−b²ng)/w.

The second is the first after the interchange of §1, since
Q′ = p h, n′ = p z and V′ = H. In particular, if a > 0
and z < g, the A,D columns pass provided

    z < a,              n+z < a V.                              (3)

Indeed a < u and 1/u < Q. The largest negative magnitude
in A alone is z, and in both columns it is n+z.

## 4. A C,D test

We claim C,D work if

    n > t,          b²a n ≤ 1+a².                                 (4)

In particular this holds for n > t and a < 0.
Use the common normal J = (b n,Q,−1) and the transverse
vectors along J × C and J × D. The overlap is
b(n−t)/√(Z V). For the raw columns use factors
√Z/(b(n−t)) and 1/√V respectively.

               C                               D
    A          (Q+u)(n−t)/(Z n)                Q
    B          (Q+u−b²(n−t))(n−t)/(Z(n+Q))     Q−(V+Q²)/(n+Q)
    E          0                               Q−(V+Q²)/(n+Q+z)
    f_C        F₀                              F₀

Here the zero uses CDE. On a vector T the second column is
Q−(V+Q²)T₂/(J·T). In particular

    F₀ = Q − (V+Q²)/(n(1+a²)+Q+a)
       = (n−t)(1+a²−b²a n) / (u(n(1+a²)+Q+a)).

Its denominator is positive since n(1+a²)+a > u.
Thus 0 ≤ F₀ < Q. In the first column the entry at B
is positive because

    u(Q+u−b²(n−t)) = b²(X−ng) > 0.

It is smaller than the entry at A, itself less than Q
since (Z−1)Q > u. The first column therefore passes.
The only possible negative entries lie in the second
column and its minimum is the B entry. Multiplication by
Q gives a product strictly greater than −V, using

    Q (Q − (V+Q²)/(n+Q)) + V = n(V+Q²)/(n+Q) > 0.

This proves (4).

## 5. Finish

Interchange as necessary to take a > 0. This preserves
n,z positive. If z > g apply (4) after the interchange,
since then n′ > t′ and a′ < 0. We may suppose z < g.

If n < t, use B,E. In B we have n < j and Pa < j,
and h > 1/j. The largest negative magnitude is at most
max(a,n/P+z). By (2) we only have to consider Pa h ≥ H.
In that case n+Pz < Pa by (2), giving n+z < a and
thus (3).

If n > t, we can assume b²a n > 1+a² by (4).
We then have z < a. Indeed

    (t+nY)(a−z) = at−X+n(g+aY)

is increasing in n, and at n = (1+a²)/(b²a) multiplying
the right side by b²a gives a²u(1+au) > 0.
Also n+z < n+a < a V. Thus (3) finishes the proof.
