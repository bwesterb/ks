# The two interior ratios are negative

Continue [064zm](064zm-one-arrow-on-a-conic.md), including
(1). This finishes its theorem for

    i = −u,      j = −J,       u,J > 0.

In particular u < r since J = z−μu > 0 and z < μr.
The ABD case is immediate below. The ACD case uses three
sectors after two-star comparisons and a short rational
subdivision in §4. For a hand proof use
[064zzi](064zzi-a-discriminant-for-one-arrow.md) after the
statement of (3) in §3.

## 1. Dropping A,D

Retain B,C,E and prescribe f_A. First take the ABD row.
Use the orthogonal directions

    H₀ = (k,−zr,z),      W = (0,1,r)

in A⊥. By ABD the first is also perpendicular to D.
The prescriptions B,C,E,f_A have positive H₀ components
since

    H₀·B = k,     H₀·C = kμ,     H₀·(uJ E) = u+μJ+zuJ,
    H₀·f_A = p(1+t²)+z(t−r).

Their W components are all nonnegative. Now D has
positive products with both W and A, namely r−u and
(1+ru)(A·A)/(1+r²). Its transverse in the two-column
test of [064m §2](064m-five-for-one-miss.md) therefore
points along W minus a positive multiple of A.
The products with A of B,C,E,f_A are nonpositive.
For E use u < r. Both columns of the test are thus
nonnegative, which suffices.

### The ACD row

Work in the orthonormal coordinates C,Y′,Z. Put

    H = 1+q²,    Z₀ = (r−pq)/H,    m₀ = (p+rq)/H,
    M₀ = k²+H Z₀²,       Δ = 1−qJ,       L = q+J.

Thus u = Z₀−m₀J and u+pJ = Z₀ Δ, so Δ > 0.
Here we have

    A = (−Z₀ H/k,q,1),     B = (p,k,0),    C = (1,0,0),
    D = (−Z₀ Δ/k,−J,1),    uJ E = ((J+pu)/k,u,uJ).

Use H₀ = (k,q Z₀,Z₀) and W = (0,1,−q) as before.
For D the transverse points along W+λ A, with

    λ = k² L/(M₀ Δ).

Use columns α and β in the ratios of **unnormalized**
directions W,W+λ A to H₀. The second transverse has
squared length H[1+k² L²/(M₀ Δ²)]. Thus first-column
products must exceed −H/M₀, and products using the
second column must exceed

    −H[1+k² L²/(M₀ Δ²)]/M₀.

Indeed W·(W+λ A) = H. The entries are as follows,
where P = J+m₀u+Z₀uJ and V = −Z₀H L/(M₀ Δ).

| Prescription | α | β |
|:---|---:|---:|
| C | 0 | V |
| B | 1/m₀ | V+H/(m₀ Δ) |
| E | uΔ/P | V+u H(1+J²)/(Δ P) |
| f_A | (1−qT)/[p(1+T²)+Z₀(T+q)] | same |

The H₀ heights are positive, and 0 < 1−qT since
q < pr < pt. The first column lies in [0,1/m₀]
by m₀ = p+q Z₀. The second-column entry for E is
between those of C and B since
P−m₀u(1+J²) = J(1+u²). For B the second entry
is smaller than the first since A·B < 0.

Thus the only product to check is V/m₀. Failure
requires

    (rJ−p) M₀ (1−qJ) ≥ m₀ k²(q+J)²,        rJ > p,              (1)

using Z₀ L−m₀ Δ = rJ−p.

## 2. Intervals for A,C,E

Stay in the ACD row under (1). By the last comparison
of 064zm §2 applied to B,E, with positive ratios 1/u,1/J
after exchange, assume

    d = u/J,      d³ < p.

In particular u < J. Use coordinates C,Y′,−Z and put

    a = (r−pq)/k,    b = (u+pJ)/k,     v = (J+pu)/(kuJ),   h = 1/J.

Represent the rays by

    C = (1,0,0),     A = (a,−q,1),   E = (−v,−h,1),
    B = (p,k,0),     D = (b,J,1),    f_C = (0,1,pt).

Drop C,A,E, keeping B,D and prescribing f_C. In C⊥
use the slope coordinate x of (0,1,x). Then the
projections of B,D and the axis have slopes 0,h,pt.
The projection of B into A⊥, projected back into C⊥,
has slope −ℓ where

    ℓ = R/(1+a²+q²+qR) = (pr−q)/(k²+r²−prq).

The projection of D to A⊥ already lies in C⊥ at slope q.

The B,D projections to E⊥ have slopes in C⊥ given
respectively by

    s_B = (p v+k h)/(k+v/u),
    s_D = (N+bv)/(JN−bvh),             N = 1+v²+h².

These projections have positive second coordinates.
For D use v J² > b since u < J. Also

    0 < s_B < s_D,       h < s_D.

For s_B < s_D, after clearing denominators the sign
is that of

    (J+pu)(1+u²)(k²J²u²+J²+2Jpu+u²) > 0.

The projected product at E is positive since the
projection of D to E⊥ has positive first and second
coordinates and can be tested against B itself.

### Sufficient inequality

We claim it suffices to have

    ℓ s_D < 1.                                                   (2)

Use the interval test of [064ze §5](064ze-one-common-interior.md).
Rotate within C⊥ to slope y = (x−q)/(1+qx), meaning
take the second and third coordinate directions along
(0,−q,1), (0,1,q). Thus y is the ratio of the second
coordinate to the third. The centres of that test are
now C,A,E with local parameters

    U = √H/a,        −m = −(1+hq)/(v√H),        g = (h−q)/(v√H).

Here g > 0 and 0 < Um < 1. Indeed
av > 1+qh follows from r−pq > k²u and pr > q.

The common slopes with E are η = g/m and g/(m+U).
The first is the new coordinate of h. We have
g/(m+U) < η/(1+U²) since Um < 1.
Use the intervals

    C   [−M,Q],      A   [−M,Q/(1+U²)],
    M = (q+ℓ)/(1−qℓ),

taking Q to be the larger of the new coordinates of
s_D and pt. Then MQ < 1 by (2) and ℓ pt < 1.
For the latter use ptR = t(t−r)/(1+t²) < 1.
Here q < h < s_D so 1−qℓ > 0.

Both common slopes are included. B,D project to the
first interval at −q,η and to the second at −M,0.
Their projections at E land in the first interval on
projecting back, by the bounds on s_B,s_D. Further
projection from E to A takes slope y to

    [(1−Um)y+Um η]/(1+U²),

which is in the second interval. The projection denominators
in 064ze §5 are positive since m+gy > 0 throughout and
Um < 1. Both cross projections increase. The endpoint
comparisons follow from 064ze (4) by the same bound
m+gy > 0 and the inclusion of both common slopes.
This checks the test assuming (2).

## 3. Scalar form of (2)

Write

    c = q/r,       G = rJ,        P = p+d,
    W = 1−pc−cG(1+dc),          J² = GW/P,       r/J = P/W.

The last identities are the equation u = Z₀−m₀J.
We have 0 < c < p and W > 0. Put

    X = 1+2pd+d²,      Y = p+2d+pd²,      U₀ = 1+pd−pd²(p+d).

Substitution gives

    J s_D = (X+dY J²)/(U₀+k²d² J²),

so (2) becomes

    (p−c)(XP+dY G W) < [k²W+PG(1−pc)] [U₀+k²d² G W/P].         (3)

Here k² = 1−p². Recall G > p.

### Small p

Suppose p ≤ 2/5. Then d < 0.74, U₀ ≥ 1,
X < 2.14, Y < 2.1. In (3) divide through by p−c.
In the first bracket on the right, the resulting quotient is

    k²(1−pc)/(p−c) + G[1+d(1−pc−k²c²)/(p−c)].

It increases with c, since the derivative of the last
fraction has numerator k²(1−2pc+c²). Use c = 0 here,
W ≤ 1 on the left, and drop the second bracket on
the right. Thus it suffices to have

    p(XP+dY G) < k²+PG.

For the coefficient of G use pdY < d ≤ P.
At G = p we need p² X + dp(X+pY−1) < 1, which
holds by the bounds above.

### Remaining range

Using F₀ = (t−r)/(1+t²) from 064zm we have
4F₀(r+F₀) ≤ 1 by completing the square in t.
Thus

    4p(p−c)(1−pc)PG ≤ k⁴ W.                                     (4)

Also (1) gives

    (G−p)(k²W+PG)P ≥ k² G p W².                                 (5)

Indeed substitute M₀ = k²+(r−pq)²/(1+q²) ≤ k²+r²,
m₀ ≥ p, 1−qJ ≤ 1 and (q+J)² ≥ J² into (1).

These constraints give a bounded range. Since W > 0,
c < 1/(G+p), so pc < 1/2. If p² ≥ 1/2, (4) then gives
p²(2p²−1) < k⁴, using P ≥ p, G > p, p−c > p−1/(2p).
This implies p < 4/5. If pG ≥ 2 then c < 1/G ≤ p/2,
so (4) gives p³ G < 1. Therefore the remaining
range is covered by

    2/5 ≤ p ≤ 4/5,      0 ≤ d ≤ 0.94,     0 ≤ c ≤ 4/5,
    2/5 ≤ G ≤ 16.

## 4. Bounded check

Run [opposite_ratios.py](opposite_ratios.py) using standard
Python. This checks only (3) in the box just stated. Each
coordinate is enclosed by rational endpoints, bisecting
closed intervals. The checker uses d³ < p, c < p, G > p,
W > 0 and (4),(5) as necessary conditions. It compares
the upper bound of the left of (3) with the lower bound
of the right, using the displayed formulas directly.

    python3 opposite_ratios.py

    5616 boxes, maximum depth 38
    {'ACE': 2784, 'AD': 455, 'axis': 1672, 'domain': 573, 'row': 132}

A branch succeeds only on certifying a strict inequality
or excluding the entire box. An unproved box raises an
exception. Together with [064zm1](064zm1-two-opposite-ratios.md)
this completes the proof of 064zm.
