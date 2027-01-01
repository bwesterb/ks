# The three witnesses are disjoint

**Theorem.** In any uncolourable family of distinct real
rays in dimension three impose all perpendicularities and
any list of required bases. Suppose five pairwise
nonorthogonal rays meet every listed basis except F.
Choose the three witnesses of
[064q](064q-witness-types.md), one at each blocker of F.
**No two of the three witnesses intersect.** In particular
the selections, F and the three witnesses contain exactly
**fourteen distinct rays**. Every one of the six noncentral
witness slots has a perpendicularity to another selection.

The remaining formal types in 064q after this result are
12 through 17. This note excludes type 10 by hand. The
reduction uses the earlier exclusions of types 0 through
9, including the bounded computations there.

## 1. Set-up

The only remaining way for two witnesses to meet, up to naming
the rays, has the three projected right angles

    ABD,         BAE,         CDE.

Here ABD means π_A B and π_A D are perpendicular, with π_A
the orthogonal projection onto A⊥. By
[064zp](064zp-intersecting-witnesses-force-positive-signs.md)
orient the blockers A,B,C to have positive mutual products.
Use [064zr](064zr-the-two-meeting-blockers.md) to make both
projected products at A and B positive. In the coordinates
of 064zr this puts us in the remaining region **w < 0**.
Write v = −w and d = −z. Thus

    A = (1,0,0),    B = (1,b,0),       C = (bT,u,1),
    D = (1,0,bn),   E = (1,b,bd),       f_A = (0,a,1),
    R = b²,         T = (a−u)/(1+a²),   g = u+T,
    P = 1/(1+R),    p = √P,             K = R P,
    v = R T−u,      Y = u²+R T²,        Δ = 1−u v,
    V = 1+R n²,     Q = (1−R n T)/u.

Here b,T,u,v are positive, a > u and 4Tg ≤ 1.
The interior choices D,E are distinct from A,B, so n,d
are nonzero. Expanding CDE gives

    R(n g+d T) = Δ + R n d Y.                                  (1)

The simultaneous interchange of A,B and D,E acts by

    u′ = p v,      T′ = p g,    a′ = 1/(p a),    R′ = R,
    v′ = u/p,      g′ = T/p,    n′ = p d,        d′ = n/p.

This is the interchange in 064zp §1 with a further reflection
of the last coordinate. It preserves Y, Δ and n d.

## 2. First choices

To drop A,D, prescribe B,C,E and f_A. The two-star table of
064zr §2 becomes

            A           D
    B       0          −n
    C       1/u         Q
    E       d           d−n
    f_A     1/a         1/a.

We need products greater than −1 within A and greater than
−V otherwise. For opposite signs assume n < 0 < d by
interchange. The table is nonnegative.

If n,d are both negative put e = −n and z = −d. By (1),

    z = (u v−1−R e g)/(R(T+eY)) < u.

Thus A passes. The largest positive entry is Q and negative
magnitudes are at most z. We have V > Q z, since multiplying
the difference by R u(T+e Y) gives

    1+u² + R e(u² g+g+T) + R² e² T(u+g) + R² e³ u Y > 0.

Hence we may assume n,d > 0. The columns for A,B with
C,D,E kept are (u,0,1/d) and (−p v,−p/n,0). By
[064zj](064zj-axes-are-free.md) no axis needs to be prescribed
here. Since P u v < u T ≤ 1/4, failure of this two-star test
requires at least one of

    n ≤ P u,             d ≤ P v,             n d ≤ P.           (2)

We use the following simple consequence of the A,D table
several times. If

    0 < Q < 1/u,         n < u V,          n d < V,              (3)

then A,D work. Indeed only the second column can have negative
entries, of magnitude at most n, and all positive entries are
at most max(1/u,d).

## 3. Either of the first two bounds in (2)

By interchange assume n ≤ P u. Thus R n T ≤ K u T < 1/4,
n < u V, and (3) works unless n d ≥ V. Suppose n d ≥ V.
Then d > 1/n and u d > 1/P.

We need a few bounds on the parameters. Equation (1) gives

    (n Y−T)(d Y−g) = u v(1+Y)/R > 0,
    (n Y−T)(u d−1) = v((1+u²)/R−n T).                         (4)

Thus n Y > T since R n T < 1. Combining with n ≤ P u,

    0 < uY−T/P = u³−T−R T(1−uT) < (u²−1)g.

So u > 1 and R > u/T > 4. Also n u ≤ P u² < u T < 1/4.

Drop A,D,E together, prescribing B,C and f_A. Apply the
[three-centre lemma](064zt1-two-slope-intervals.md) with
G = E scaled to last coordinate one. Its parameters are

    t = 1/(R d),      h = 1/d,      q = d−n.

Use

    U = 1/u,
    L = max(1/(d−n), n/V, 5/(3d), (5/(3d)+2R n/3)/V).

Every entry of the maximum is less than u. Indeed
u(d−n) > 1+R−1/4 and the last entry is bounded above
by (5+2R)n/3 ≤ (5+2R)u/(3+3R) < u.

At A the slopes of B,C,f_A are 0,1/u,1/a. At D they
are −n/V, Q/V, 1/(aV). These all fit. The image of f_A
in the third plane already comes from A⊥.

At E the projections of B and C have positive second
coordinates and slopes −l_B,−l_C respectively, where

    l_B = 1/(K d),
    l_C = (d g−1/K)/(u d²−d−v/R).

We claim 1/d < l_B < l_C < 5/(3d). For the denominator,

    1−1/(u d)−v/(R u d²) > 1−1/5−1/100 > 3/4

since v/R < T and u T < 1/4. Use g/u < 5/4 for the
upper bound, and K g−u = P v > 0 for l_C > l_B.
Thus for l = l_B or l_C the return to D has slope

    ψ(−l) = (−(1+R n d)l + R n)/V

between −L and 0, as required. The two projections are
mutually acute since B = E−bd(0,0,1) and π_E C has
negative last coordinate. All tests pass.

## 4. The mixed bound

The remaining possibility is

    n > P u,            d > P v,            n d ≤ P.

In particular u d < 1 and v n < 1. If n Y > T, the same
holds after interchange by (4). The second equation of (4)
and its interchanged version would then give

    n > (1+u²)/(R T),          p d > (1+P v²)/(R p g),

so n d > 1/(P R² T g) > P, impossible. Equality n Y = T
is ruled out by (4). Hence n Y < T and d Y < g.
By (1),

    Δ−R n g = R d(T−nY) > 0.

This implies 0 < Q < 1/u. Apply (3) unless n ≥ u V,
and apply the interchanged test unless d ≥ v(1+K d²).
In particular n > u and d > v in the remaining case.

We now drop A,C,D or, in the interchanged coordinates,
B,C,E. Put

    L = (g+n Δ)/(V(1+T v)),       U = max(d,1/a).

By [064zt2](064zt2-choosing-the-side.md) choose the side
with L U < 1. Apply the three-centre lemma with G = C,
so t = T, h = u, q = Q. The prescriptions are B,E,f_A.

At C the projection of B has positive second coordinate
and slope −L₀, where L₀ = g/(1+T v). We have

    L₀ > 1/Q,     ψ(−L₀) = −L,     L > L₀.

Indeed the numerator after clearing the first inequality
is T(Δ−R n g) > 0. The second follows by substitution.
The affine map ψ fixes −1/Q and has derivative
(T+n)/(T V) > 1 since R n T < 1. This gives the third.
The projection of E at C is the common normal of C,D
by CDE, and f_A is already in A⊥.

Finally at A and D the prescribed slopes are respectively

    0, d, 1/a       and       −n/V, (d−n)/V, 1/(aV).

They are in the required intervals since
V(1+T v)(L−n/V) = g(1−n v) > 0. This verifies the last
application of the lemma. All the possible failures in
(2) have now been excluded.
