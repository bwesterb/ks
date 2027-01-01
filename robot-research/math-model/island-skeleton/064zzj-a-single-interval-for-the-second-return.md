# A single interval choice for the second return

**Lemma.** In [064zn §6](064zn-a-return-to-the-second-interior.md),
the entire larger y case works with B,C,E as centres. This
replaces the bounded check of 15,871 boxes, and also the
negative-u use of §2 of that note. The size of y relative
to 5/4 plays no role.

Use the simultaneous sign reversal of the
[tables](064zn1-tables-for-the-second-return.md). In these
signs the assumptions we need are

    u = −v < 0,       a = −r < 0,      t = (r−v)/(1+r²) > 0,
    z ≥ t,            v z < 1,         0 < m ≤ P/z.

Indeed in the original signs §6 has y ≥ √(1+u²)−u ≥ 2T,
n ≤ P/y. After reversal z = y, t = T, m = n.
Recall the rays

    A = (1,0,0),    B = (1,b,0),    C = (−bt,−v,1),
    D = (1,0,−bm),  E = (1,b,−bz),  f_B = (b,−1,−r),

and the identities

    L = 1+v²,     M = z+v,        b² = L/(Mt),      Z = L+b²t²,
    P = p² = 1/(1+b²),            K = 1−P,          H = 1+K z²,
    w = b²t−v = (1−vz)/M > 0,    h = L/t+v,
    G = 1−Kz(t+v) = Pwh > 0,     H−Pzh = 1−vz > 0.

## 1. Two intervals

Keep A,D and prescribe f_B. These three are independent
by the blocker assumptions and meet all the required
bases away from the three dropped stars. Use the orthonormal
coordinates with axes

    p(1,b,0),     p(b,−1,0),     (0,0,−1).

The centres B,E,−C have representatives

    (1,0,0),       (1,0,n),       (s,k,1),

where n = bpz, s = bp(t+v), k = pw. This is
[064zu](064zu-unequal-intervals.md) with

    V = 1+n² = H,       q = (1−ns)/k = G/(pw) = ph.

Write slopes in units of p, dividing the last coordinate
by p times the second. In these units, put

    N = max(m/P,r),       J = 1/(Ph),
    I_B = [−J,N],         I_E = [−J,N/H].

We have N < h since m/P ≤ 1/z ≤ 1/t < h and rt < 1.
The actual lower endpoints are −pJ = −1/q. Both
strict width products in 064zu equal N/h < 1, and
the endpoint comparisons there hold.

The slopes of the projections of A,D,f_B are

    at B       0,      m/P,          r
    at E     −z/H,    (m/P−z)/H,    r/H.

They lie in the stated intervals since z/H < J.

## 2. One return

The projection of f_B at C is already generated from
the B interval because f_B lies in B⊥. By CAE, the
projection of A at C lies in E⊥. It is the common normal
of C,E, at slope −J in both lists. Thus only the projection
of D at C needs to be added. In particular there is no
pair of extra generators to compare in C⊥.

In the original coordinates write

    D' = D + b(t+m) C/Z.

This is the projection at C. Its second coordinate in
the new frame is pb W/Z, where

    W = Z−w(t+m) = L+vt−wm > 0.

Indeed wm ≤ Pw/z < t/z ≤ 1, since Pw = Kt−Pv.
The slopes on projecting D' back at B and E are

    R_B = [m Z−(t+m)]/(P W),
    R_E = [(m−Pz) Z−G(t+m)]/(P H W).

For instance the first and third coordinates of D' in
the new frame are p[1−b²(t+m)(t+v)/Z] and b[m−(t+m)/Z].
Projecting to E⊥ replaces the third by the third minus
n times the first, divided by H.

At m = 0 both returns equal −J. The first increases in m,
as the derivative has sign

    Z(Z−1−wt) = Z(v²+vt) > 0.

The second increases too, being the increasing affine
function of the first given by the map ψ in 064zu.
For the two upper bounds use

    wm < 1,       wm ≤ Pw/z < Pwh = G.

The first gives R_B ≤ m/P. The second gives
R_E ≤ m/(PH) by comparison of the numerators. Thus
both returns lie in the intervals. The three-star
criterion proves colourability.
