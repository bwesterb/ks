# Tables for the repeated interior

In the type 13 configuration of
[064q](064q-witness-types.md) the projected right angles
are ABD, BCD, CDE. We use four two-star tests. Each time
drop a blocker and an interior, prescribe the blocker's
axis and keep the three other selections. All prescribed
rays are then pairwise nonorthogonal and meet every listed
basis away from the two stars.

## 1. Coordinates

By [064zb](064zb-three-blockers-span.md) the blockers span.
Hence we can take

    A = (1,0,0),    B = (1,b,0),    C = (bT,u,1),
    f_A = (0,a,1),  f_B = (b,−1,a), f_C = (1+a²,b,−ab),
    T = (a−u)/(1+a²),    g = u+T = a(1−aT),
    R = b²,    P = 1/(1+R),    K = R P,
    w = u−R T,     n = P w,      ρ = u−n = K g.

Here b,u are positive by reflections. To see the form of
the axes use f_A ⟂ A and f_B ⟂ B,f_A, then take the
remaining axis by perpendicularity and impose f_C ⟂ C.
The second and last components of f_A are nonzero since
the blockers each block only one axis and B is not an
axis. The case u = 0 would give ABC, excluded by 064q.
Also T,g are nonzero by independence.

By ABD the second coordinate of D vanishes. BCD says
C·D = P(B·C)(B·D), so

    D = (1,0,b n).

In particular n ≠ 0, and n+T = P g. Put

    L = 1+u²,       Z = L+R T²,     Δ = 1+u w,
    q = 1−R n T,   U = u²+q,       V = 1+R n²,
    Q = q/u,       J = 1+n w,      N = P+K Z,     M = V+Q².

Here q > 0. Only n T > 0 needs checking, in which
case T,w > 0 and R n T = K w T < g T ≤ 1/4,
since g T = aT(1−aT).

CDE now gives

    W = (b n,Q,−1),       E = s C−u W,

since C × D = u W and E is distinct from C and
nonorthogonal to C. Thus s is finite and nonzero.
The following identities use only multiplication.

    n+Q = J/u,        V−n ρ = q,       V−n Q = ρ(n+Q),
    u² M = V Z−R P² g² = J N,          V = K J+P,
    U = Z−K T g,      J = Z−K g²,      U g−J T = u Z,
    U + R u n Z = Δ N,                 P g U−J N T = n Z q.

Finally, write

    δ = 1+a²−R n a,
    H = u(n(1+a²)+Q+a) = U+u P g(1+a²).

## 2. Tests at A,D and B,D

Use [064m §2](064m-five-for-one-miss.md). For A,D the
raw slopes have factors 1 and 1/√V. For B,D they have
factors √P and 1/√V. The common normals and transverse
directions are the same as in
[064zz §2](064zz-the-cycle-forces-a-negative-product.md)
and [064zzb §3](064zzb-no-cycle-with-one-repeated-interior.md).
Substitution gives

              A                       D
    B         0                      −n
    C         1/u                     Q
    E        (s+u)/(u(s−Q))          (s Q+V)/(s−Q)
    f_A       1/a                     1/a,

              B                       D
    A         1/n                    −n
    C         0                       ρ
    E        −1/(s+ρ)                (ρ s−V)/(s+ρ)
    f_B       h/P                     h,       h = (1+a n)/(w−a).

As everywhere below a test is used only when its
denominators are nonzero. Products of entries in one
column and across columns must exceed the thresholds

              first        second        across
    A,D        −1           −V            −V
    B,D        −1/P         −V            −V/P.

## 3. Test at C,E

Use common normal Z π_C D with transverse vectors
W and W + u M C/(Z s). The common normal has products
U,J,u² M,Z δ with A,B,D,f_C respectively. The factors
in the following table are b/√Z and b/√(Z+J N/s²).

              C                       E
    A         u n Z/U                 (u n Z+J N T/s)/U
    B         Z                       Z+N g/s
    D         0                       P g/s
    f_C       H/δ                     H/δ

Products must exceed −Z/R within C and −(Z+J N/s²)/R
otherwise. This follows directly by normalization, as the
common normal has length u√(M Z) and the cosine between
the transverse vectors is √(Z/(Z+J N/s²)).

## 4. Test at C,D

Use [064zp §4](064zp-intersecting-witnesses-force-positive-signs.md)
or take common normal W with transverse vectors Z π_C D and
W × D. Their inner product has the sign of g. Including
the sign in the first factor gives √Z/(b P g) and 1/√V.

              C                       D
    A         P g U/(Z u n)           Q
    B         P g/Z                  −ρ
    E         0                       s
    f_C       F                       F,

    F = P g δ/H = Q−M/(Q+u+P g(1+a²)).

Products must exceed −R P² g²/Z within C and −V
otherwise. Here W·E = −u M, while
(W × D)·E = −s u M, explaining the simple entry s.
