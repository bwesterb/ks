# Eliminating the one-arrow type

**Theorem.** Type 17 of [064q](064q-witness-types.md)
is impossible. In the real three-dimensional setting with
all perpendicularities imposed, suppose five independent
rays meet all listed bases except F. Let A,B,C block the
three axes of F and D,E block none. If the projected right
angles

    ABD,    BDE,    CDE

hold, then the family is colourable.

This finishes [064zm](064zm-one-arrow-on-a-conic.md) and
[064zo](064zo-one-arrow-forces-positive-signs.md). Those
notes and the exclusion of types 0 through 7 reduce us
to a single choice of signs for the three blockers. The
remaining proof here is by hand, including a polynomial
expansion in [064zq2](064zq2-the-return-bound.md). No
bound on the number of rays or bases is needed.

**Corollary.** In an uncolourable family as in 064q,
**at most one** of the three blockers has perpendicular
projections of D,E. These projected right
angles need no listed bases. Indeed if BDE and CDE hold,
choose any witness at A. It gives ABC, ADE, or an angle
that can be named ABD by exchanging B,C or D,E. These
are types [7](064za-two-witnesses-using-the-interiors.md),
[18](064o-three-points-on-one-conic.md), and 17 respectively,
all excluded.

## 1. Parameters

Use 064zm §1. We recall the chart and record the
inequalities for the remaining signs.

    B = (1,0,0),    C = (p,k,0),    k = √(1−p²),   0 < p < 1,
    Z = (0,0,1),    Y = (0,1,0),    Y′ = (k,−p,0),
    f_B = Z−tY,     f_C = Z−TY′,    tT = 1/p,        t,T > 0,
    A = Z−rY−k R B = Z−sY′−k S C,
    D = ((j+pi)/k,i,1),     E = ((−1/j−p/i)/k,−1/i,1).

Here f_B,f_C are the axes blocked by B,C respectively.
Now

    R = (t−r)/[p(1+t²)],    S = (T−s)/[p(1+T²)],
    S = r+pR,     R = s+pS,    k² R = s+pr,     k² S = r+ps,
    0 < r < t,    0 < s < T,   4pRS ≤ 1.

The last inequality follows by completing the square
in pR(1+t²)−t+r = 0. In particular

    pR < 1/2,       pS < 1/2,       p r s < 1/4.

The two ratios i,j are finite and nonzero. The angle ABD
amounts to

    j = −z−μ i,        z = k² R/(1+r²),      μ = (p−rs)/(1+r²),
    j+s = −μ(i+r),     j+pi = z(ri−1).

Here μ ≠ 0 since equality gives ABC, excluded in 064q.
Also i ≠ −r, since that gives D = A. Exchanging B,C swaps
i,j and r,s and changes the angle to ACD. Exchanging D,E
replaces i,j by −1/i,−1/j.

We use the two-star comparisons in 064zm §2. For example
the test at B,D drops B,D and keeps A,C,E and f_B. We
write BD for this test and similarly for the other pairs.
The comparisons work with the signs above. We retain the
table and product identities of that section but redo
the signs.

## 2. Two comparisons for like signs

For i,j positive the BD test passes if

    k²(r+i)+(j+pi)(rj−si) > 0,
    k²+j²+pij−pi³/j−p²i² > 0.                                  (1)

Indeed the maximum in the table is (j+pi)i and we only
need to test it against the two possible minima. The
second inequality follows whenever (j/i)³ ≥ p.

We will also need CD at negative ratios i = −u, j = −J.
Let

    0 < q = J/u ≤ 1,      W = 1+pq,      U = q+p.

Assume J < s and r < q s. Then CD passes if

    [k²(1+J²)+u²W²](s−J) > u W U(1+sJ).                          (2)

This is the calculation of [064za §3](064za-two-witnesses-using-the-interiors.md).
To see it with the current parameters, exchange B,C in
the table of 064zm. The largest entry is u W(1+sJ)/(s−J)
and the least is −U. For the latter the only comparison
needing explanation is for A, whose second entry u₀ satisfies

    (s−J)(u₀+U) = qs−r+J(1/q−q)+J²(s/q−r) > 0.

### Positive i and j

In this case μ < 0 and i > 1/r. Thus

    j/i < (rs−p)/(1+r²) < s/r.

Use (1) at CD, exchanging B,C. The first inequality
holds since si > rj. Writing q = i/j, suppose q³ < p.
Since rs > 1/q and p r s < 1/4, we have p < q/4,
q < 1/2, and p < 1/8.

Use CE, applying (2) to E in place of D with
u = 1/i, J = 1/j. Then u < r < q s and J = q u.
The right side of (2) divided by s−J is

    W U (u/s+q u²)/(1−q u/s) < 0.45(1+u²),

using W < 17/16 and U < 5/8. This suffices.

## 3. Negative i and j

Let u = −i, J = −j, so J = s+μ(r−u).

First suppose μ > 0. If u < r, use AD exactly as in
[064zm2 §1](064zm2-two-negative-ratios.md) for ABD.
The signs needed there are μ > 0, A·B and A·C negative,
and A·E < 0, which follows from u < r. Thus u > r,
J < s. If u ≤ J, the CE comparison (1) works since
r u < s J and J/u ≥ 1.

If μ < 0, either u,J are both above r,s respectively or
both below. Exchange B,C when needed to arrange u ≥ J.
We will need only that ordering and those two alternatives,
so the exchange of ABD for ACD does no harm.

In either case take q,W,U as in (2). For BE the second
test in (1) passes. Failure of its first test requires

    r < q s,      k²(J/s)(1+ru) ≤ W(1−r/(sq)).                    (3)

Hence the first comparison for CE passes. We can assume

    k² J² ≤ p/q+p²−q²−pq                                         (4)

by its second comparison. This also excludes q = 1.

### The case μ < 0

Now rs > p. From 4p R S ≤ 1 and
R S ≥ r s/(1−p)² we get p < 1/3. Then q < 13/20 by
(4), since its right side decreases in q, increases in p
and is negative at q = 13/20 and p = 1/3.

If J ≥ s, then ru > p/q, contradicting (3) since

    k²(1+p/q) > W

by q²+pq+p² < 1. Thus J < s and u < r. Put c = u/s.
By (3),

    c < q W/(W+k² q²) < 1/2.

The middle expression increases with q and p and is
2847/5732 at the above endpoints. Use CD. The left
of (2) minus the right, divided by s, is

    k²(1−qc)−W U c + u²[(1−qc)(k²q²+W²)−q W U].

The constant is positive by k² ≥ 8/9, q ≤ 13/20,
W ≤ 73/60 and U ≤ 59/60, with gap at least 13/7200.
The square bracket is positive by 1−qc > q U and W ≥ 1.

### The case μ > 0

Recall u > r and J < s. If p s u < 1, use the three
sectors of 064za §5. In that construction exchange D,E
so that the positive ratios are 1/u,1/J. The two
negative slopes in the original coordinates are −u,−J,
so use w = u and h = J in that note. If t ≤ u prescribe
f_B. Otherwise prescribe f_C, using p u T < 1. The
only facts needed there about A are that its two
projections have slopes r and s in the charts Z−xY and
Z−yY′, and that A·B,A·C are negative. The interval
conditions there are u ≥ r, s > J and p s u < 1.

Suppose now that p s u ≥ 1. Put h = 1/u. We have

    h ≤ p s < k²/2,       q = J h < p s² < k⁴/(4p),

using k² R = s+pr and p R < 1/2. Then

    p < 1/2,        q < 9/20.                                  (5)

Indeed if p ≥ 1/2, we have s² < 9/16, q < 9/32,
so r < q s implies μ = (p−rs)/(1+r²) > 8/25. Thus

    p s u < p s(r+s/μ) < (9/32)(9/32+25/8) < 1.

For p ≥ 2/5 the second bound in (5) follows from
q < k⁴/(4p). For p < 2/5 use (4) and J = q/h > 2q/k²,
giving 5q² < p/q+p²−pq. This fails at q = 9/20
even for p = 2/5.

## 4. A single slope range for the last negative ratios

Drop A,B,E and prescribe C,−D,−f_B. Write

    a = k R,      e = W/(kJ),      ae > 1,
    A = (−a,−r,1),     E = (e,h,1),     −D = (u U/k,u,−1).

The strict inequality follows from R > s > J. In the
three planes use second coordinate one and last coordinate
l. Thus our vectors are

    B_l = (0,1,l),    A_l = ((l−r)/a,1,l),
    E_l = (−(h+l)/e,1,l).

Use the sign test of [064zd](064zd-three-stars-by-inner-products.md).
The centres span since r+h > 0. Let P_X denote the
projection to the plane at X. A useful slope is that of
P_A C,

    L = S/(1+R s),         r < L < min(t,p/s),       h L < p².

Indeed 1+R s = A·A−r S, L−r = R(p−rs)/(1+R s)
and S = t(1+rt)/(1+t²) < t. For L < p/s use rs < p.
All projections will stay in the slope range

    −1/L < l ≤ L,

with **positive second coordinate**. In the B plane all
products in this range are strictly positive. The common
normals AB,BE,AE have slopes

    r,       −h,         (e r−a h)/(a+e)

in their respective planes. These belong to the range,
and the normals have positive mutual products by testing
in the B chart, since every pair includes a vector in B⊥.

### Maps of the slope range

Projecting to B keeps l. Projecting B_l to A or E moves
l toward r or −h respectively, by immediate return in
[064s §3](064s-widening-all-sectors.md), since the common
normal has positive product with B_l.

For E to A and A to E the changes in slope are respectively

    −(1+r l)F(l)/D_A,        −(1−h l)F(l)/D_E,
    F(l) = a(h+l)+e(l−r),
    D_A = e(1+a²+r l)+a r(h+l),
    D_E = a(1+e²−h l)−e h(l−r).

Here the denominators are the new second coordinates
times e(A·A) and a(E·E), respectively. Both are positive.
For D_A take l = −1/r to get a(ae+hr−1) > 0.
For D_E use e/a < e² and h L < 1. Both maps are
increasing since the determinant of their fractional
linear form has the sign of ae+hr−1. They thus move
toward the common slope F(l) = 0, proving invariance.

### Starting the projections

For C,−D the projections at B have slopes 0,−h and those
at A have slopes L,r. For the latter use ABD and

    P_A(−D) = [(u−r)/(1+r²)] B_r.

The prescription −f_B already belongs to B⊥ at slope
−1/t. At E we use that

    C·E_l > 0,           (−D)·E_l > 0                            (6)

throughout the range. Indeed these decrease with l.
At L the required inequalities reduce respectively to

    L < 1/(pJ),          L(hW+U J) < 1−q².

For the first use L < p/s and J < s. For the second,
h ≤ p s and (5) give

    L(hW+U J)+q² < p(pW+U)+q²
                 = 2p²+pq+p³q+q² < 1.

Consequently P_E C and P_E(−D) have positive second
coordinate and slope above −1/L. Test against B₀ and
B_L by projecting these vectors to E and using (6).
Both slopes are negative by direct projection.

### The signs for 064zd

Every common normal has positive product with each
prescription and its projection in the third plane.
For the AB and BE normals this follows by the B chart.
For the AE normal use (6) and the B chart. These are
the first two tests of 064zd.

In fact every nonempty word of projections of a
prescription has positive product with every prescription.
This is immediate for target −f_B by the B chart.
For the other targets it is also immediate if the word
ends in B or E, by the B chart or (6). If it ends in
A, the target −D works by the formula for P_A(−D).

For target C with last letter A we test the previous
arrival against A_L. Remove consecutive copies of A.
For a previous arrival in B this passes, and in E use

    A_L·E_l = 1+L l − (L−r)(h+l)/(ae) > 0.

Indeed for l ≤ −h the last term is nonnegative, and for
l > −h the expression is greater than 1−L h.
For the length-one word, the tests of C against its own
projection and the projections of −D,−f_B are already
clear. This proves all required signs, completing the
proof for negative ratios.

## 5. Opposite signs

See [064zq1](064zq1-dropping-both-and-an-interior.md).
The proof again uses two-star tests followed by three
compatible intervals.
