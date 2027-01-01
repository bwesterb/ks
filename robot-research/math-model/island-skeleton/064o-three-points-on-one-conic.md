# Three single blockers on one conic

Take any finite set of real rays in dimension three, imposing all
perpendicularities and a list of orthogonal triples.

**Theorem.** Suppose five pairwise nonorthogonal rays meet every
listed basis except F. Three of them block one axis of F each.
Call the other two D,E, both interior relative to F. If at each
of the three blockers A the projections of D,E onto A⊥ are
perpendicular, the system is colourable.

This deals with the common-pair case of the 1,1,1 row in
[064p](064p-blockers-by-octants.md). There is **no bound on the
number of bases** at any of the five rays. The proof uses
two-star repairs, a three-star construction and a few polynomial
inequalities. [064zzo](064zzo-hand-inequalities-on-the-conic.md)
proves them by hand. A short exact checker is in §7.
The other patterns of right angles in 1,1,1 are left open here.

There is also a useful hand restriction. If the three right
angles exist, then on unit representatives

    (D·E)² ≤ 1/5.                                               (1)

## 1. A conic and its secants

Take D,E unit with c = D·E > 0. For a unit blocker A,
perpendicularity of the projections means

    (A·D)(A·E) = c.

Write dᵢ,eᵢ for the coordinates of D,E in F. On the plane of
vectors perpendicular to axis i the maximum of this product
over unit A is

    (c − dᵢeᵢ + √((1−dᵢ²)(1−eᵢ²)))/2.

This follows by taking the bisector of the two projections,
or by the sum and difference of their unit vectors. If a
blocker exists, |c + dᵢeᵢ| ≤ √((1−dᵢ²)(1−eᵢ²)). For the
lower bound use |c − dᵢeᵢ| ≤ √((1−dᵢ²)(1−eᵢ²)) and c > 0.
Thus

    dᵢ² + eᵢ² + 2c dᵢeᵢ ≤ 1−c².

Summing gives (1).

Rescale and rotate so D = (1,0,0), E = (1,e,0), e > 0.
Put l = 1+e² = 1/c² ≥ 5 and L = √l. A blocker with first
coordinate one has form (1,u,v) with u²+v² = eu. Hence use
representatives

    A(t) = (1+t²,e,et).

The three parameters are distinct, finite and nonzero since
the blockers differ from D,E. The axis of F blocked by A(t)
can be written

    f(t,z) = (1,(tz−1)/e,−(t+z)/e),     f(t,z)·A(i) = (i−t)(i−z).

Both D,E are interior so the first coordinate and the second
root z are nonzero. Reflecting the third coordinate negates
all parameters and roots. Exchanging D,E sends **both**
t and z to L/t and L/z respectively. Use first two coordinate
vectors (1,e,0)/L and (e,−1,0)/L to check this.

For i < j with second roots y,z, perpendicularity of their
axes gives

    h = (1+ij)/(j−i),    k = (l+ij)/(j−i),    z = (y+k)/(1−hy).   (2)

Where we divide by 1−hy below, i,j are positive so numerator
and denominator cannot vanish together. Another identity, for
three different parameters t,i,j, is

    (i−t)(i−z)(j−t)(j−z) =
        C(i,j) [l+t²+(1+t²)z²]/(l−1),
    C(i,j) = A(i)·A(j) = (l−1)(1+ij)+(1+i²)(1+j²).                (3)

Indeed A(i),A(j) have perpendicular projections into f(t,z)⊥,
since each projection is on a different one of the other axes.

## 2. Two-star repairs

Drop D and A(t) from the selection. Prescribe E, the other
two blockers and f(t,z). These four are independent. In
[064m §2](064m-five-for-one-miss.md) take

    H = (0,−t,1)/√(1+t²),        W₁ = (0,1,t)/√(1+t²),
    W₂ = (−e,1,t)/√(l+t²),       P = W₁·W₂ = √((1+t²)/(l+t²)).

All four prescriptions have nonzero H coordinate. The two
ratios of that test are

| Prescription | First ratio | Second ratio |
|:---|---:|---:|
| E | −1/t | 0 |
| f(t,z) | 1/z | 1/(Pz) |
| A(i), i ≠ t | (1+it)/(i−t) | −Pi |

It suffices that every negative product in the same column
exceed −1, and every negative product across columns exceed
−1 after multiplication by P. This includes products from the
same row.

If all three parameters have the same sign take 0 < a < b < d,
with roots x,y,z. Write hᵢⱼ,kᵢⱼ as in (2). The test at d
works for z < 0 or z > h_bd. Indeed apart from the axis all
entries are nonpositive with magnitudes bounded by h_bd and
Pb respectively, and h_bd > b. By exchanging D,E we also
finish if x < 0. Assume x,z > 0. If y > 0 then z > k_bd.
If y < 0 then x > 1/h_ab, and (2) for a,d gives

    z > (1+k_ad h_ab)/(h_ab−h_ad) > h_bd.

The last step uses h_ad = (h_ab h_bd−1)/(h_ab+h_bd).

## 3. Isolating the mixed case

We may now take parameters −s,a,b with s > 0 and 0 < a < b,
with roots x,y,z respectively. Put

    r = s²,     m = (l+r)/(1+r),     W = ms.

At −s the test of §2 works if

    b < W     and     (x < −1/s or x > b).                         (4)

Indeed the first column other than the axis lies in (−s,1/s],
with every negative entry also greater than −b. The second
lies in [−Pb,0], and P² = 1/m. For x < −1/s the axis adds
a first entry in (−s,0) and a negative second entry whose
magnitude times P is below s. For x > b both new entries
are positive with 1/x < 1/b. These give the required strict
inequalities, using P²b/s < 1.

Exchanging D,E sends (s,a,b) to (L/s,L/b,L/a) and W to
L³/W. The exchanged test works if

    a > W/l     and     −l/s < x < a.                             (5)

We claim that failure of both tests requires

    a ≤ W/l,     b ≥ W.                                           (6)

Indeed (3) gives (a−x)(b−x) > 0. The conditions on x in
(4),(5) therefore cover all possibilities. By exchange it
suffices to prove that b ≥ W, a > W/l imply −l/s < x < a.
For this write n = (l−1)/(1+r) = m−1 and

    J = C(a,b)/[n(a+s)(b+s)],
    D₀(X) = J(m+X²) − (a−X)(b−X).

Then D₀(x) = 0 by (3). We have J > 1 since the numerator of
J−1 is

    (1+a²)(1+b²) + n(1−as)(1−bs) > 0.

If the second term is negative its magnitude is less than
nbs < b² by b ≥ W. Thus x > b is impossible. By the first
two polynomial checks in §7, for b ≥ W and a ≥ W/l,

    2(J−1)l − r(a/s+b/s) > 0,       r D₀(−l/s) > 0.

These give the positive linear and constant coefficients of
D₀(−l/s−t), up to positive factors. The quadratic coefficient
is J−1. This proves the claim.

From now on use (6) and exchange D,E if needed to ensure
r² ≤ l. In particular as ≤ r(l+r)/(l(1+r)) ≤ 1 and a < s.

## 4. Controlling the axes

Use

    h = (1+ab)/(b−a),     k = (l+ab)/(b−a),
    p = (1+a²)/(l+a²),    q = (1+b²)/(l+b²).

Both C(−s,a) and C(−s,b) are positive. For the first use
as ≤ 1 and for the second use b ≥ ms > ns. Applying (3)
at b and at a gives

    (s+z)(z−a) = C(−s,a)[l+b²+(1+b²)z²]/[(l−1)(s+b)(b−a)],
    (s+y)(b−y) = C(−s,b)[l+a²+(1+a²)y²]/[(l−1)(s+a)(b−a)].

We deduce the strict bounds

    z < −s or z > h,          −s < y < min(b,1/(ps)).             (7)

For the first, the only interval to exclude is a < z ≤ h.
There the left side is at most (s+h)(1+a²)/(b−a), but the
right side is larger even at a by inequality F of §7,

    C(−s,a)(b²+1/p) > (l−1)(s+h)(s+b).

For the second, we already have −s < y < b. At y ≥ 1/(ps)
we have (s+y)/(1+p y²) ≤ s. The second identity would then
contradict inequality G of §7,

    C(−s,b)(l+a²) > (l−1)(s+a)(b−a)(sb−1/p).

If qhs < 1, use the test of §2 at b. In this case as < 1.
Indeed at a = 1/s we would have bs > 1 and

    (1+b²)(s+b) − (l+b²)(b−1/s)
      = [(1+r)(b²−nsb+m)]/s > 0,

giving qhs > 1. The first column away from the axis is
−1/b, −h, (bs−1)/(b+s). The last entry is greater than
−1/b and less than both s and 1/h, using as < 1. The
second column is 0, −√q a, √q s. So within or across
these columns the required bounds follow from h > a,
qhs < 1 and the bounds on the last entry. For z > h the
extra first and second entries are positive and smaller
than 1/h and 1/(√q h). For z < −s they are negative with
magnitudes below 1/s and 1/(√q s). This finishes the test.

## 5. Choosing three sectors

It remains to consider

    qhs ≥ 1.

We will drop D, A(a), A(b) together, selecting E, A(−s)
and f(b,z). Use the following inequalities,

    ab > 1,       ps < u = (hb−q)/(qk+b) < a.                    (8)

To justify them, qhs ≥ 1 means a ≥ a₀ = (b−qs)/(1+bqs).
By check H of §7, r > 1. Checks I,J give

    a₀b > 1,       u(a₀) > s(1+r)/(lr+1),

where u(a₀) uses a₀ in place of a in h,k. The expression

    u = [a(b²+q)+(1−q)b]/[b²+ql−(1−q)ab]

is increasing in a, and p ≤ (1+r)/(lr+1) since as ≤ 1.
Finally (u−a)(qk+b) = (1−q)(1−ab). This proves (8).

Define two increasing functions on 0 < t < h,

    g(t) = (1+kt)/(h−t),      j(t) = (1+ht)/(h−t).

Here g(t) > j(t), qg(1/b) = 1/a, qg(u) = b, j(a) = b.
Thus 1/b < u. Choose v just above max(s,1/(pb)) so that

    v > s,    1/b < pv < u,    y < 1/(pv).

There is room by (7),(8). Choose w just above g(pv) with

    qw < b,       (k−v)qw < 1+hv,
    w < −z if z < −s.

Indeed qg(pv) < b. For the second inequality use

    (1+hv)(h−pv) − q(1+kpv)(k−v)
        = (1−q)(b+v)(bpv−1) > 0.

For the third use y = (z−k)/(1+hz) from (2). If z < −s
then 1+hz < 0 since hs ≥ 1/q. Thus y < 1/(pv) gives
g(pv) < −z. Note qw > 1/a ≥ s.

Choose t in (pv,a) with qw < j(t) < w. This is possible
since j(pv) < g(pv) < w and j(a) = b > qw. Put

    δ = (a−t)/(1+at),       0 < δ < a,
    (a−δ)/(1+aδ) = t,       (b−δ)/(1+bδ) = j(t).

In each of the three perpendicular planes take the closed
sector of angle 90° given by these representatives.

* At D use the cone spanned by (0,1,δ) and (0,δ,−1).
* At A(a) use Pₐ(λ) = (0,a,−1) + λ(−e,1,a) for
  −pv ≤ λ ≤ 1/v.
* At A(b) use P_b(ρ) = (0,b,−1) + ρ(−e,1,b) for
  −qw ≤ ρ ≤ 1/w.

Each pair of endpoints is perpendicular by construction.
Every basis at one of the dropped rays has at least one of
its other two rays in the sector, up to sign. If both are
endpoints choose just one. Different pairs in a plane have
no perpendicularities between them. Thus it suffices to
check that choices at different stars and the prescribed
rays have nonzero inner products.

## 6. Checking compatibility

Products with the two endpoints at D are positive throughout
the sector at A(a), since pv < t < v. Here we used t < a < s.
For A(b) use qw < j(t) < w. Between the two other sectors,

    Pₐ(λ)·P_b(ρ) = (b−a)(h+λ−ρ+kλρ).

At (−pv,1/w) positivity is w > g(pv). At (1/v,−qw) it is
(k−v)qw < 1+hv. The other two corners are positive because
pv < h and 1/w < h. Bilinearity gives positivity throughout.

E and A(−s) have positive products with both endpoints at D
by 0 < δ < a ≤ 1/s. Their products with Pᵢ(λ) are ei and
e(i+s)(1−λs) respectively, positive by v,w > s.

For f(b,z) its products with the two endpoints at D are
proportional with the same positive multiplier to

    j(t)z−1,     z+j(t).

Both are positive for z > h since j(t) > qw > 1/a. Both
are negative for z < −s since j(t) < w < −z. The product
with Pₐ(λ) is (b−a)(1+hz)(1+yλ)/e, nonzero by (7) and the
choice of v. The product with P_b(ρ) is proportional to
z−ρ/q, nonzero since either z > h > a > 1/(qw), or z < −w.
This proves the compatibility and finishes the construction.

## 7. Exact polynomial checks

For a hand proof use [064zzo](064zzo-hand-inequalities-on-the-conic.md)
in place of this section.

Run [conic_check.py](conic_check.py) with assertions and SymPy.

    python3 -B conic_check.py

These are coefficient tests, with no approximations or sampling.
In §3 put U = b/s = m+w, V = la/s = m+lv, where v,w ≥ 0 are
local variables. Write J−1 = N/Y with Y = nr l(l+V)(1+U).
Multiply the two claimed inequalities by Y, then subtract
respectively

    (n⁴+n³)(1−rv)²,     (n⁵+n⁴)(1−rv)².

The resulting polynomials in r,n,v,w have 140 and 209
positive terms including the constants, and no negative terms.

For §§4–5 use U = b/s, V = a/s. The other checks clear
positive denominators in the following differences.

| Check | Positive expression |
|:---|:---|
| F, G | Left side minus right side in §4 |
| H | 1−qhs |
| I | a₀b−1 |
| J | u(a₀)−s(1+r)/(lr+1) |

Use U = m+w, V = m/[l(1+v)] with v,w ≥ 0, as permitted
by (6). In I,J use V₀ = a₀/s = (U−q)/(1+rUq) instead of V.
The substitution in each row uses t,u ≥ 0, local to this
table. Each entry counts positive terms after expansion,
including a positive constant. There are no negative terms.

| r | l | F | G | H | I | J |
|:---|:---|---:|---:|---:|---:|---:|
| t/(1+t) | 5+u | 2550 | 1085 | 182 | | |
| (4+9t)/(4+4t) | 5+u | 2652 | 1155 | | 105 | 572 |
| 9/4+t | r²+u | 3229 | 1344 | | 105 | 572 |

The checker tests H at r = 1 directly, giving 28 positive
terms. The rows cover l ≥ 5 and 0 < r ≤ √l.
