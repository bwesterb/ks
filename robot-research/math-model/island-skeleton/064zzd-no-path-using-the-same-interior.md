# No path using the same interior

**Hand theorem.** Type 13 of [064q](064q-witness-types.md)
is impossible. Suppose five pairwise nonorthogonal real
rays A,B,C,D,E in dimension three meet all listed bases
except F, imposing all perpendicularities. Suppose A,B,C
block different axes of F and D,E block none. If the
projected right angles

    ABD,       BCD,       CDE

hold, then the system is colourable. Here ABD means
π_A B ⟂ π_A D, with perpendicular projection to A⊥.
There is no order bound. The bases realizing these right
angles need not be listed.

In particular, after
[064zw](064zw-the-same-blocker-and-different-interiors.md)
and [064zzb](064zzb-no-cycle-with-one-repeated-interior.md),
the only remaining pattern of 064q is **type 14**. The first
two blockers on the path must use different interiors.

Use the coordinates, identities and tests of
[064zzd2](064zzd2-tables-for-the-repeated-interior.md)
throughout. In brief,

    A = (1,0,0),    B = (1,b,0),   C = (bT,u,1),
    D = (1,0,b n),  W = (b n,Q,−1),   E = s C−u W,
    T = (a−u)/(1+a²),   g = u+T,    w = u−R T,
    R = b²,      P = 1/(1+R),      K = R P,
    n = P w,     ρ = u−n = K g,    Q = (1−R n T)/u.

Here b,u > 0. For a pair of stars we prescribe the axis
of the dropped blocker, keeping the other three selections.
For three stars we specify the axis explicitly.

## 1. Negative n

Write e = −n, v = −w. Then T > e > 0, a > g > u,
Q > 1/u and V < u Q by V−q = n ρ.

For s < 0 the A,D table works. The maxima are at most
1/u,Q respectively since e < Q. The E entries exceed
−1/Q and −V/Q respectively. Thus every product clears
its threshold. For s > Q both columns are nonnegative.
We are left with 0 < s ≤ Q.

### If T ≤ u

Drop A,D,E keeping B,C,f_A. Reflect the first coordinate.
Now D = (1,0,b e). Rescale E to

    (b t,h₀,−1),   t = (s T+u e)/(s+u),   h₀ = u(Q−s)/(s+u).

We have e < t < T and 0 ≤ h₀ ≤ Q. Apply
[064zzd1](064zzd1-three-stars-with-negative-product.md)
with G = E and upper bound Q. For the lower bound we
need a number strictly above −1/Q and below zero.

The reflected B,C are (−1,b,0),(−bT,u,1). The slopes
of B,C,f_A at A are 0,1/u,1/a and those at D are
e/V,Q/V,1/(a V). At E the slope for f_A follows from
its membership in the first interval. For C the slope is

    (u M−s Z)/(u² M+s Z Q),

strictly between −1/Q and 1/u. For B it is X/Y with

    X = (J−s g)(s+u),
    Y = s² Z+u² M+u(Q−s)(g s−J).

In fact the second coordinate of π_E B is b Y/|E|²,
using the unscaled E. Both

    Y−u X = e u J + g U s + Z s²,
    Y+Q X = J(N+s(U−T s)/u)

are positive since T s ≤ u Q < U. Hence Y > 0 and
again the slope is strictly between −1/Q and 1/u.

Thus a lower bound strictly above −1/Q can be chosen
to include all the needed slopes at A,D and these two
at E. The projection of f_A from the first interval then
fits automatically. The two extra projections of B,C
at E have positive second coordinates. Their product is
positive by

    |E|² B·π_E C = b(g u² M+s Z J) > 0.

The lemma fills the stars.

### If T > u

First use B,D. We have h < 0 and |h| < 1/a since
a e < a T < 1. All entries in B are nonpositive.
In D the largest is ρ < a, the smallest exceeds −V/ρ.
The only remaining test is P ρ < e V, since
1/(s+ρ) < 1/ρ. Failure thus gives u ≥ K v J.

Now u v < 1/4. Indeed if K < 1/2 use u v < R u T.
Otherwise use u v ≤ 2u² < T g ≤ 1/4. Hence Δ > 3/4.

Change C,E. The only possible negative entries are at A,
the smaller in C. The largest positive entry in each
column is at B. For this, use J T < U g and H/δ < Z.
The latter follows from U < Z, δ > 1+a² and

    u P g < min(a²,Z−1) ≤ Z a²/(1+a²)

with equality in the last comparison
when a² = Z−1. For the first bound use u < g < a and
u P g < u² + u T < u² + R T² = Z−1, since n < 0 gives u < R T.

Within C we are safe since U+R u n Z = Δ N > 0.
The test for the overall extremes reduces to

    Δ Z s² − K u v Z g s + U J > 0.

The discriminant is negative since U/Z ≥ 3/4,
J > 1, g² < 2T g ≤ 1/2 and u v < 1/4.
This completes the case n < 0.

## 2. Positive T and n

Now 0 < n < u < g < a, 0 < Q < 1/u and V > q.
For s > 0 the C,E table is nonnegative, since
R n = K w < a so δ > 0.

For s ≤ −u the A,D table works. All entries are at
most 1/u. The E entry at A is nonnegative, and that
at D is at least (u Q−V)/(u+Q) = −n ρ/(u+Q) > −n.
Thus only the D column has negative entries, all at
least −n.

For −u < s < 0 drop A,C,D and keep B,E,f_C.
Apply [064zt1](064zt1-two-slope-intervals.md) with
G = C. We can use a sufficiently large negative lower
endpoint and a sufficiently small positive upper
endpoint. Indeed all slopes required in that lemma are
nonpositive. At A,D these are the A,D table entries
for B,E with the D column divided by V, and for f_C
they are −a and −(a+n(1+a²))/V.

At C the projection of E is the common normal W with
D. For f_C the slope is −a and the return to D is
already included. For B the slope and the return to D are

    −g/(1−T w),        −(g+n Δ)/(V(1−T w)),

both negative since T w < T g. The extra generators B
projected at C and f_C itself have positive second
coordinates and positive product B·f_C. Thus the lemma
applies.

## 3. Negative T and positive g

Write d = −T. Thus 0 < d < n < u, ρ > 0 and
V > q > 1. In particular V/Q > u > ρ.
Here H > 0 by its formula in 064zzd2.

### The middle interval

Drop C,D if

    −V/Q < s < V/ρ.                                             (1)

The first column entries at A and B are positive and
below Q. For A use

    P g U/(Z u n) − Q = T u M/(n Z),

and for B use P g < u. The entry F is in (−ρ,Q)
since

    M < (Q+ρ)(Q+u)

by V−q = n ρ. Within the first column all products
pass, even for negative F. Indeed the common normal W
has positive product with A,B,f_C. At C the projected
products of f_C with A and B equal its original positive
products with them. For the other comparisons, apart
from s all entries lie in [−ρ,Q]. We have ρ Q < V,
and (1) gives both tests for s.

### Above the interval

Suppose s ≥ V/ρ. When δ > 0 the C,E table is
nonnegative, using

    u n Z s > n V Z > d J N.

Otherwise a > 0 and R n ≥ a+1/a. Change B,D.
Here h > 0 and h ≤ a since h−a = δ/(w−a).
Also n h < V by V(w−a)−n(1+a n) = (R n−a)J.
The D entry of E lies in [0,ρ), and

    s+ρ ≥ V/ρ+ρ > u > a,      s+ρ ≥ 2√V > 1/w.

These prove the products with the negative B entry of E.
All products involving −n pass since n ρ < V and n h < V.

### Below the interval

Suppose s = −p with p ≥ V/Q. In the A,D table both E
entries are nonnegative and at most 1/u,Q respectively.
Thus the test passes unless a > 0 and a V ≤ n. Indeed
n Q < V and 1/u < Q. For the negative root a we have
−1/a < d < n by d = (u−a)/(1+a²) and g > 0.

In the remaining case use C,E. We have

    δ ≥ a/n + a²,         u δ ≥ g(1+a K/n+a²),

using g = a(1+a d), u−n = K g. Only D has a negative
entry, −P g/p. In fact B in E is positive by N < Z,
p > u > g. The entries at A,B are at most Z since

    u n + J N d/(Z p) < u n + V < U

by V−q = n ρ. They therefore pass against −P g/p.
For H/δ it suffices to show K g H < u δ Z.
Use d g/Z < g/u < a/n+a² to get

    K H/Z = K(1+K d g/Z+u P g(1+a²)/Z)
          < K + K²(a/n+a²) + K P(1+a²)
          < 1 + a K/n + a²,

since K+K P = 1−P². This gives the claim.

## 4. Last sign

For g < 0 use [064zzd3](064zzd3-a-negative-last-overlap.md).
These cases are exhaustive since T,g,n cannot vanish.
