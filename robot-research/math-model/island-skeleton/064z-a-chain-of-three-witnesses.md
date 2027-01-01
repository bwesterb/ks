# A chain of three projected right angles

**Hand theorem.** In the real three-dimensional setting of
[064q](064q-witness-types.md), type 6 is impossible. More
explicitly, suppose five independent rays meet all listed
bases except F. Three of them A,B,C each block a different
axis of F and D,E block none. If

    ABC,    BCD,    CDE

in the projected right-angle notation, the system is
colourable. All perpendicularities are respected, with
no size bound.

We use the coordinates of [064x §1](064x-two-reciprocal-blockers.md).
For the two- and three-centre tests, dropping centres means
prescribing the other selected rays and one axis whose
blocker was dropped. It remains to hit the stars at the
dropped centres, as in [064s](064s-widening-all-sectors.md).

## 1. Coordinates and three tests

In the B chart and the exchanged C chart respectively use

    B = (1,0,0),    C = (p,k,0),    A = (a,r,−1)
    C = (1,0,0),    B = (p,k,0),    A = (b,s,−1).

Here p = rs, k² = 1−p², H = 1+r², V = 1+s², a = sH/k,
b = rV/k. In particular

    p ≤ 1/3,    k² ≥ 2p√(HV),    p²H/k² < 1/4.

The axes f_A, f_B have slopes t, −1/t in the B chart
using the last coordinate over the middle one. In the C
chart f_A, f_C have slopes T, −1/T, where T = 1/(pt).
We have t > r and T > s.

Comparing the two projections in each right angle gives

    B chart     D = (1,0,d),     E = (−m,h,1),
    C chart     D = (p,k,ky),    E = (e,−y,1),

    d = ky,    m = (y−ph)/k,    e = (h−py)/k.

Indeed the B projection of D is along the third axis, and
D cannot be perpendicular to B or equal to B. So y is
finite and nonzero. Its C projection has two nonzero
components, giving the displayed form for E by CDE.
We have e ≠ 0 by independence. Write

    G = 1+y²,    J = 1+d²,    K = G+e²,    x = 1/h if h ≠ 0.

For [064m §2](064m-five-for-one-miss.md), take the common
normal of the dropped pair and a transverse unit in each
plane. Use ratios α,β of transverse to normal components.
Products in each column must be above −1, and mixed products
times the inner product of the transverse units above −1.

**Drop B,D and use f_B**, when h ≠ 0. Use the same directions
as in 064x §2. Products involving the rescaled second column
must exceed −J.

| Prescription | α | √J β |
|:---|---:|---:|
| A | −1/r | −(1+ad)/r |
| C | 0 | −py |
| E | x | Gx−py |
| f_B | −1/t | −1/t |

**Drop C,D and use f_C** for y positive. In the C chart
take common normal (0,−y,1), and transverse units along
(0,1,y) and (−kG,p,py) with inner product P = p/√J.
Products involving the rescaled second column must exceed
−J/p².

| Prescription | α | β/P |
|:---|---:|---:|
| B | −1/y | y |
| A | (y−s)/(1+sy) | v = y+G/[s(1+sy)] |
| E | 0 | y−h/p |
| f_C | (y−T)/(1+Ty) | (y−T)/(1+Ty) |

Here the first column lies in [−1/y,y), so when h ≥ 0
it suffices that v/y and v(h/p−y) are below J/p².
After clearing factors this reads

    y(1+sy) > pr/k²,      hL < 1,
    L = r[1+sy+Vy²]/[G(1+ad)].                                 (1)

**Drop C,E and use f_C** for y < s. In the C chart take
common normal (0,1,y), and transverse units along (0,−y,1)
and (−G,−ey,e) with inner product e/√K. Products in the
rescaled second column must exceed −K and mixed products
times e must exceed −K.

| Prescription | α | √K β |
|:---|---:|---:|
| B | −y | −ey−pG/k |
| D | 0 | −p/k |
| A | g = −(1+sy)/(s−y) | eg−bG/(s−y) |
| f_C | j = −(1+Ty)/(T−y) | ej |

## 2. Positive y and h > py

For y < s the C,E table works immediately since all
entries are nonpositive and e > 0. Take y ≥ s.

First let d ≤ a. Drop A,B,D and prescribe C,E,f_A.
Use [064x §§3,5](064x-two-reciprocal-blockers.md) with

    l = py/J,    σ = Gx−py,    Q = max(t,x,σ).

In the same notation the three intervals are

    A [B₀(−l),Q],      B [−l,Q],       D [−l,Q/J].

We still have lQ < 1. For t use pyt ≤ pta/k < 1
by 064x (1), and for x,σ use pyx < 1 and pyσ < J.
The checks of widths, common normals and mutual projections
in 064x §5 apply unchanged. At d = a the map D₀ is constant,
which gives the same weak containments.

The changed prescription E gives slopes x,σ/J at B,D.
Its slope at A is

    r + a²(1−y/s)x/[1+a²/H+r(1+ay/k)x] ≤ r.

For the lower bound write E/h = ((p−xy)/k,1,x).
If xy ≤ p, adding the nonnegative first component to B(x)
increases the slope of its projection to A, with denominator
still positive by the displayed formula. If xy > p then E/h
is a convex combination of B(x),D(x) because xy−p < k²xy.
Both projections to A have positive middle components and
slopes at least B₀(0) = D₀(0). This finishes the check.

Now let d > a. Then y > sH/k² so the first inequality
of (1) holds. If x > L, (1) applies. If x < L, use B,D.
Indeed L < r since

    G(1+ad)−(1+sy+Vy²) = sy(r²+Hy²−sy) > 0.

The negative magnitudes in both columns are bounded by
(1+ad)/r. We have x(1+ad) < rJ since d > a, and

    (Gx−py)(1+ad) < rJ

is exactly x < L. The first-column test uses x < r.
We treat x = L below.

## 3. Projections for B,D,E

For the equality case of §2 and a later case assume
y > 0, h ≥ 0, m > 0. Drop B,D,E and prescribe A,C,f_B.
In the B chart use

    B(q) = (0,1,q),   D(q) = (−dq,1,q),   E(q) = ((h+q)/m,1,q).

The common normals BD, BE, DE occur at slopes
0, −h, −h/(1+md). Projection from D,E to B keeps the
slope, and B to D divides it by J. The other maps are

    E to D     [(1−d/m)q−dh/m]/J
    B to E     P(q) = [(m²+h²)q−h]/[1+m²−hq]
    D to E     U(q) = [(m²+h²−md)q−h]/[1+m²−h(1+md)q].

On the ranges used below both denominators are positive.
P increases and U has derivative of sign m−d. For hq < 1,
P(q) lies between q and −h and U(q)−P(q) has the sign
of −q. The slopes of the A,C projections at E are

    q_A = [m(a−m)−h(r+h)]/[r(1+m²)+h(1+am)]
    q_C = [pm−kh]/[k(1+m²)+pmh].

They are at least P(−1/r), P(0) respectively, since adding
a positive first component increases these projection slopes.
The projections of A,C at B,D use the B,D table, dividing
the second column by J.

### Equality x = L in §2

Here h > 1/r, and m > 0 since Ly > p. For the latter
inequality expand the numerator after removing r to get

    k²yG−s²y−s > 0

using k²y > sH. Also m < d since h > py, and

    m(d−m) < pyh < h²

by d−m = p(h−py)/k and m < d = ky.
Take

    N = max((m²+h²)/h, dh/(mJ)),
    B [−N,0],    D [−N,0],    E [P(−N),0].

In the E to D map the minimum is −dh/(mJ).
The maximum is nonpositive since P(−N) > −(m²+h²)/h
and m(d−m) < h². In the reverse direction U decreases with U(0) = P(0)
and U(q) ≤ 0 for q ≤ 0 by the same inequality.
Also −N ≤ P(−N) ≤ −h, giving the other maps.
For A,C in the D plane the negative magnitudes are
at most h since (1+ad)/(rJ) < 1/r < h and py < h.
At E note q_C < 0 and q_A < 0 since
m(a−m) < m(d−m) < h². All common normals are included.
The width at E uses the product of B(−N)
with E(0), equal to one. The other widths are immediate.

## 4. Remaining positive y

If h < 0 the B,D test has only nonpositive entries.
Now take 0 ≤ h < py, so e < 0. The second inequality
of (1) holds automatically by the C,D table. Thus assume

    y(1+sy) ≤ pr/k²,     λ = ad = sHy ≤ p²H/k² < 1/4.             (2)

If s ≥ 2/3 we have r ≤ 1/2 and y/s ≤ r²/k² < 1. Use
C,E. All first entries are nonpositive with magnitudes
at most (1+sy)/(s−y). The negative magnitudes of the
rescaled second entries are at most bG/(s−y), while
their positive entries are at most |e|(1+sy)/(s−y).
Since |e| ≤ py/k it suffices that

    pry(1+sy)V < k²(s−y)².

By (2) this follows from r²(1+√V) < k², as
r²(1+√V) ≤ 2r²+pr ≤ 2/3.

If s < 2/3 use §3. Here d ≤ m ≤ y/k, d < a. Put

    M = (1+ad)/(rJ),      Q = max(0,q_A,q_C).
    B [−M,Q],      D [−M,Q/J],      E [P(−M),Q].

We have M ≥ 1/r > py > h by (2). Also MQ < 1.
Indeed q_C ≤ pm/k gives M q_C ≤ (1+λ)sy/k² < 1.
And q_A ≤ am/r gives

    M q_A ≤ (1+λ)λ/(k²r²) ≤ (1+λ)(s²+p²)/k⁴ < 225/256.

The E to D numerator is a convex combination of q and
−h. Both denominators in §3 are positive since hQ < 1
and d ≤ m. As U increases, its lower endpoint is at
least P(−M/J) and its upper endpoint at most P(Q/J).
This gives all mutual projections. The common normals
belong since P(−M) ≤ −h, and the prescribed projections
belong by §3. The widths reduce to 1−MQ > 0, using
B(−M)·E(Q) for E. This completes the positive half.

## 5. Negative y and the two-centre tests

Write y = −u with u > 0. First suppose e < 0, or
h < −pu. If su ≥ 1 the C,E table has a nonnegative
first column and nonpositive second, so it works.
If su < 1 use B,D. The first column is nonpositive.
In both columns positive entries are at most pu since
(a k u−1)/r ≤ pu. Their products with the negative
magnitudes are below J because

    pu/r < 1,   pu/|h| < 1,    pu(G/|h|−pu) < G−p²u² = J.

Hence take e > 0. The first C,E column lies between
min(0,g) and u with ug > −1. The rescaled second
entries are at most eu. Thus it suffices to check their
negative magnitudes times eu are below K. The D row
always passes by 2eu ≤ K and p < k. The last row passes
by uj > −1. In B,A the tests reduce respectively to

    epu/k < 1+e²,        ebu < s+u+se².                         (3)

If both hold we are done. Otherwise we have

    h < ru/s,       e < bu/s.                                    (4)

Indeed the first failure requires e < pu/k and pu ≥ 2k,
and the second gives e < bu/s, equivalent to h < ru/s.

We claim we can assume

    u > s/V,                                                      (5)
    and, if r > 1/2,       u > sV/k²,      h ≤ G/(rJ−pu).        (6)

For r ≤ 1/2 and u ≤ s/V, we have pu < 2k and bu ≤ p/k
≤ s/(2k) < 2s. Then (3) holds.

For r > 1/2 we have s < 2/3 so J > su. If h > G/(rJ−pu)
use B,D. Here x < r, since G > J−su. Negative magnitudes
are at most 1/r in both columns, and

    Gx+pu < rJ,        (aku−1)/r < rJ.

For the last inequality we need H(su−1) < r²k²u².
Use su−1 ≤ s²u²/4 and r²k²/H > 8/45 > s²/4.
This gives the required products.

Thus h ≤ G/(rJ−pu). If u ≤ sV/k² we have u ≤ 13s/8
and ru ≤ 13/24. This precludes pu ≥ 2k. Also

    rh(1−s²) ≤ (1−s²)/(k²−s/2) < 5/4

by u/G ≤ 1/2 and s²−5s/8+1/9 > 0. Now the second
test in (3) follows from

    k²(s+u+se²−ebu)
      = s(k²−r²u²)+u[k²−rh(1−s²)]+sh²
      ≥ s[8/9−(13/24)²−(13/8)(5/4−8/9)] > 0.

This proves (5),(6).

## 6. A three-plane construction for the remaining negative y

Drop A,C,D and keep B,E, choosing between f_A and f_C
below. In the C chart use

    A(q) = ((q−s)/b,1,q),   C(q) = (0,1,q),
    D(q) = (k(uq−1)/p,1,q).

The AC, CD, AD common normals are at s, 1/u and
z = 1/(Vu−s) respectively, all positive by (5).
Projections to C keep q. The other projection formulas
use c = pk/b = sk²/V and W(q) = p²+k²u²+k²uq.

    C to A     F(q) = [s+(b²+s²)q]/[1+b²+sq]
    D to A     L(q) = [−1/s+(b²+s²+Vu/s)q]/[1+b²+V+(s−Vu)q]
    C to D     U(q) = [q+k²u]/W(q)
    A to D     P(q) = [q+k²u+cu(q−s)]/[W(q)−c(q−s)]

All four maps increase where the respective denominators
are positive. Indeed each ordered pair of chart vectors at
0,1 has cross product a positive multiple of its centre,
and all three centres have positive mutual products. We
verify the denominators as part of the proof.

### Upper endpoints

In C the projected slopes of B,E are 0,1/u. In A they
are s and w, where w is the slope of the projection of
E = (e,u,1). Its middle component is positive since

    u(1+b²)+s−sbe > 0

by (4). Thus w ≥ F(1/u), by adding the positive first
component. In D the projected slopes of B,E are

    R_B = 1/(k²u),     R_E = (G+puh)/(k²Gu−ph).

Both are above 1/u. To check the denominator of R_E
and of L(R_E), it suffices to show

    Δ(h) = k²[(1+b²+V)(k²Gu−ph)−(Vu−s)(G+puh)] > 0.

Indeed G+puh > J by e > 0. The expression decreases in h.
For r ≤ 1/2 use (4) and expand

    Δ(ru/s) = k⁴u³+k²sHu²+(1−r²−2p²−r²p²−r⁴)u+k²s > 0

since p ≤ 1/3. For r > 1/2 use (6), giving

    Δ(G/(rJ−pu)) = GHJ(k²u−sV)/(J−su) > 0.

Also the denominator of L(R_B) times k² equals H+s/u > 0.
Put

    R = max(R_B,R_E),      Q = max(s,z,R,L(R),w).

### Choosing the axis and lower endpoints

If T ≤ Q use f_A and set l = 0. Otherwise use f_C and
set l = −1/T. Then 1+lQ > 0, so l > −u by Q ≥ 1/u.
Set

    m₀ = min(z,F(l)),       M₀ = max(R,P(Q)).

We use the intervals

| Plane | Slopes |
|:---|:---|
| A | [m₀,Q] |
| C | [l,Q] |
| D | [P(m₀),M₀] |

The C width holds by 1+lQ > 0. We check the A width
next. Since 1+sq > 0 on [l,Q], F(q) lies between q and
s there. If m₀ = F(l), then A(m₀)·A(Q) has the sign
of C(l)·A(Q) = 1+lQ > 0. Otherwise m₀ = z < s and

    A(z)·B = k+p(z−s)/b > 0,
    A(z)·E = u+z+e(z−s)/b > 0

using (4). Since A(z) = D(z), both A(z)·D(R) and
A(z)·A(L(R)) are positive by projection. We also obtain
A(z)·A(w) > 0. For the remaining possible maximum R
we need only consider R ≥ s. Then D(R) has first component
at least that of A(R), since the components agree at z and
k u/p > 1/b by (5). As z < s this gives

    A(z)·A(R) ≥ A(z)·D(R) > 0.

Thus the A width holds in every case.

### Checking the projections

We have l ≤ m₀ ≤ z ≤ Q. The projections between A,C
lie inside by the bounds on F. Also U,P have positive
denominators on [l,Q] by l > −u and k²u > c.
Both send their intervals into [l,Q]. Indeed U(q) lies
between q and 1/u, and P(q) between q and z. Subtracting
q gives numerators k²(q+u)(1−uq) and
(k²/V)(q+u)(1−q/z) respectively.

For the upper end U(Q) ≤ P(Q), by Q ≥ s. At the lower
end P(m₀) ≤ P(F(l)) ≤ U(l). For the second comparison
project C(l) to D directly or first via A. The indirect
route subtracts a positive multiple of A before projecting
to D since s−l > 0. The slope decreases, since

    D·(C(l) × A) = (p/s)(Vu−s+l) > 0

by 1+lz > 0. Here D = (p,k,−ku), and the ordered basis
D(0), D(1) of its plane has cross product a positive
multiple of D. Both projected middle components are positive.

Thus all projections between these intervals are inside
except for the return from D to A still to be checked.
In particular all common normals are present, since U(1/u)
= 1/u and P(z) = z. The prescribed projections are included
by the bounds at B,E and by the choice of axis.
For the return from D to A, the two projections A to D
to A send either A endpoint toward A(z), with positive
middle component. Indeed in unit directions based on this
common normal the coefficient along it stays fixed and the
transverse coefficient is multiplied by the squared unit
overlap of the centres. The starting endpoint has positive
product with A(z) by the A width. Hence L(P(m₀)) and
L(P(Q)) have positive denominators and lie in the A interval.
If M₀ = R ≥ P(Q), we also have L(R) ≤ Q with positive
denominator as checked above. This proves containment for
the whole D interval by monotonicity.

Finally D(P(m₀)) is a positive multiple of the projection
of A(m₀), so its product with D(M₀) has the sign of
A(m₀)·A(L(M₀)), positive by the A width. All three
intervals therefore qualify for [064s](064s-widening-all-sectors.md).
This finishes the negative half and the theorem.
