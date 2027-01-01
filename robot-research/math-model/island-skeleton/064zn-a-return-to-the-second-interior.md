# A return to the second interior

**Theorem, with polynomial sign checks.** Type 9 of
[064q](064q-witness-types.md) is impossible at every order.
Five independent real rays A,B,C,D,E meet every required
basis except F. The first three block different axes of F
and the interiors D,E block none. The projected right angles

    ABD,     BAE,     CAE

suffice for colourability with every perpendicularity respected.

We drop two or three of the selections. One range uses
three centres B,C,E with A,D and the axis at B prescribed.
[064zzj](064zzj-a-single-interval-for-the-second-return.md)
handles that range without subdivision. Of the eight sign
checks in §8, only seven are now needed.

## 1. Setup

Use the [tables](064zn1-tables-for-the-second-return.md), referred
to below as the tables. They contain the coordinates, the
exceptions already ruled out by earlier types, and the full
tests including the bounded case. Here are the parameters.

    A = (1,0,0),    B = (1,b,0),    C = (−bt,u,1),
    D = (1,0,−bm),  E = (1,b,−bz),         b > 0,
    L = 1+u²,       t = (u−a)/(1+a²),     g = u−t ≠ 0,
    M = L/(b²t),    z = u+M,              Z = L(M+t)/M,
    P = 1/(1+b²),   K = 1−P,              H = 1+K z²,
    U = H/P,        V = 1+b²m²,           ρ = 1+M/t,
    w = u+L/M,      j = Pw = Pu+Kt,
    h = L/t−u,      f = (1+ua)/(u−a).

Take u > 0 unless stated otherwise. All denominators we use
are nonzero. We use 4t(t−u) ≤ 1 and the identities in the
tables repeatedly. In a counterexample the A,B test fails, so

    max(u/z, j/z, P/(mz), −j/m, −Pu/m) ≥ 1.                       (1)

The names of pairs or triples below give the dropped stars.
All other choices are kept. When an interior is dropped we
also prescribe the axis specified in the tables. With only
blockers dropped, [064zj](064zj-axes-are-free.md) recovers F.

## 2. A useful C,E test with m positive

Only the case u positive is needed after 064zzj. The negative
case is kept here to document the original route. Suppose

    t > 0,    t > u,    a < 0,    1+ua > 0,
    z,w > 0,             0 < m ≤ P/z,        z ≥ U j.

For u < 0 assume also z ≥ 5/4. Then **C,E work**. Here M > 0, h > f > 0, ρ/z > h,
and z ≥ H w > w gives M² > L. If u < 0 then
z > √L+u ≥ 2t by the quadratic for t.
In both signs we have

    P (|u|+1/z) < M.

For u ≥ 0 this follows from M² > L. For u < 0 multiply
by (L+Mt)/t and use t/z ≤ 1/2 and M > |u|.

In the C,E table the absolute C entry at D is at most ρ/z,
since |u| z m < M−m. The magnitude of the negative E entry
there is (M w+m h)/(M−m), larger than w. For u < 0 the
C entry at D is negative too. Its magnitude is less than
this bound since |u|M < L by w > 0, so ρ|u| < h.
It is also strictly less than z, as at m = P/z the required
inequality reduces to

    |u| M + M t < z²(L+Mt).

This uses z > 1 and |u|M < L. Thus the C column passes.
For the remaining products it suffices to check

    Δ = U(M−P/z)z − ρ(M w+(P/z)h) > 0.                            (2)

Indeed the positive entries are at most ρ/z and the
largest negative magnitude increases with m up to P/z.

For u ≥ 0, check 1 of §8 gives U j > z when M ≤ u+5/4.
So M > u+5/4 and check 2 proves (2). For u < 0 use
check 3, since 0 < −u z < 1 and t ≤ 1/2.

## 3. Positive t and positive m

Here z > u, j > 0, h > 0 and a < u. First suppose z > j.
Then m ≤ P/z by (1). When z ≥ U j we must have t > u.
Indeed if t < u then jh > 1 and U > zh, impossible.
Also a < 0 and 1+ua > 0 by g = a(1+ua)/(1+a²).
Thus §2 applies.

All remaining cases with m z < H work by **B,E**.
Here z < U j, U > z h and U > z |a| when a < 0.
The latter follows from

    L − t|a| = (1 + u² + u²a² − u|a|)/(1+a²) > 0,

using M < z. If a > 0 then a < u < z and Pa < j.
Hence the B column passes since m a < 1 when a > 0,
by m ≤ P/z in that case. The largest negative magnitude
in the two columns is at most z. Multiplication by the
positive entries gives products less than U in magnitude
as required.

The only remaining possibility is z ≤ j and m z ≥ H.
Then t > u, a < 0 and |a|j < |a|t < 1.
Also M ≤ K(t−u), so Mt ≤ 1/4, P ≤ 1/5.
The **B,D,E rectangle** of the tables §4 applies.

## 4. Positive t and m = −n negative

**First use A,B,C if n ≥ min(Pu,t).** All initial signs
in the tables §3 hold by substitution, with 1−g/z = (M+t)/z
less than Z. In the six tests there, the first is immediate.
For the second use

    P Z − j t = M t(L−u t)/(L+Mt) > 0.

Indeed the positive part of (1−j/n)(1−t/n) is at most
max(1,j t/n²). The third and fourth tests use 0 < 1−u/z < 1.
For the fifth, (1−Pu/n)(1−t/n) ≤ 1 by the hypothesis on n.
For the last, the only difficulty could be j > z and t > n.
Then (1−j/z)(1−t/n) < j t/(zn) < P Z/(zn), as needed.

Now suppose n < min(Pu,t).

* If a > 0 use **B,E**. Here t < u, j > Pu > n and
  h > 1/j since jh > 1. The negative magnitudes in B are
  bounded by u and the largest negative magnitude overall
  is z+n/P < z+w. Use U > (z+w)h.
* If a < 0 and t < u use **C,E**. Here −u < f < 0.
  In the D row the E entry lies between −w and h, and
  the C entry has negative magnitude ρ u n/(M+n) < z,
  since n(u−t) < tz. The largest positive entry in C
  is ρ/z, so that column passes. The largest positive
  entry overall is h since ρ/z < h. Both z h and w h
  are less than U by the identities in the tables.
* Otherwise a < 0 and t > u, so 0 < f < h < ρ/z.
  Try **C,E** again. The E entry at D lies between −w
  and h and the C entry has negative magnitude less than
  ρu. In C use u < z for the product with ρ/z. For
  products involving E, we have ρu h < U since u h < 1
  and ρ < U. The last inequality follows from
  U−ρ = (uz+1)²/(Mt). Thus the only possible failure is

      w ρ/z ≥ U.

  As U−w h = b² z(M+t) and ρ/z−h = (t−u)(1+u z)/(t z),
  this implies

      L(M+t) z² ≤ (t−u)(1+u z)² ≤ (t−u)L(1+z²).

  Hence z³ ≤ t−u < 1. Now **B,E** work. The negative
  magnitudes are less than u in B and at most z+u overall.
  The positive entries are at most max(1/j,h), since
  −a < h. Within B use Pu < j and u|a| < 1.
  For the rest use U > (z+w)h and U > w/j, with
  w = u+L/M > u+z.

## 5. Negative t, positive z

For the rest of the proof put

    T = −t,      R = −M,       H₀ = −h = L/T+u.

Thus R,T > 0, a > u and 4T(u+T) ≤ 1.
Here z = u−R > 0, j < 0 and |j| H₀ = 1+K g z > H.
If m < 0 both B,E columns are nonpositive. Suppose m > 0.

First **B,E** work for m < H/H₀. In B, m < |j|
and a|j| ≤ aT < 1. The positive entries in both
columns are at most m/P and the negative magnitudes
at most H₀. We used H₀ > a from L/T > a−u, which
follows from T = (a−u)/(1+a²).

Next **A,D** work if

    z (1+L m/R)/u < V.

Indeed the left factor z bounds negative magnitudes in
both columns and (1+L m/R)/u bounds positive entries.
In A alone use z < u.

Consequently m ≥ H/H₀ and

    R² − L m z + L u m²/T ≤ 0.

This implies m < T z/u and R/z ≤ √(L T/u)/2 by the
discriminant. In fact **R/z < 1/2**. For u ≥ 1/2 use
T ≤ 1/(2+2u) and L < 2u+2u². For u < 1/2 combine
H/H₀ ≤ m < T z/u to get

    R/z = u/z−1 < (L+uT)/H−1 ≤ u²+uT < 1/2.

We now use **A,B,C**. The two useful bounds are

    P/m ≤ R (L+uT)/(L+RT+Lz²) < 5R/4 < 5z/8,
    1 < T/m ≤ (L+uT)/H < 5/2,       T/m−1 < 3L/5.              (3)

Indeed R < u/3, hence RT < 1/12 and K > 12/13.
So H > 1+2u²/5, which proves both upper bounds for T/m.
The initial signs in the tables hold. In particular
P+u j < 0 since 1+u w = L z/M, and
|j| z/P = (1+u z)z/R > 1.

Of the six tests in the tables §3, the first is immediate.
For the second, the positive part of (1−|j|/m)(1−T/m)
is at most (T/m−1)² < (5/2−1) 3L/5 < Z.
For the third use R/z < 1/2 and T/m−1 < 3L/5.
For the fourth the positive part of the subtracted fraction
is at most

    (T/m−1)(R/z)/Z < 3/10 < 1−P/(mz).

In the last two products 1−T/m is negative, so both pass.

## 6. Negative t, z = −y negative and u y < 1

As R = u+y and w = (u y−1)/R, we have j < 0.
If m > 0 all A,D entries are nonnegative. Put m = −n,
n > 0. In B,E we have only positive entries in E, of
size at most y. Since a < H₀ and U−y H₀ = (1−u y)/P,
the only possible failures there are

    n y ≥ H       or       y ≥ U |j|.                             (4)

### Small y, with y ≤ |j|

We must have n y ≥ H. In A,D the positive entries are
at most 1/u and the negative magnitudes at most L n/(R u),
since R u < L. Thus unless

    u² < T/n ≤ yT,

the test passes, using V > L n²/(RT).

Reverse signs simultaneously as authorised in §1. Apply
the **B,D,E rectangle** of the tables §4 with the new signs.
We have m z = n y ≥ H, 0 < z ≤ j after reversal, a < 0
and |a|j ≤ |a|T < 1. Also RT ≤ (u+T)T ≤ 1/4 using the
original signs, so P ≤ 1/5. For the remaining condition,
return to the original positive u. We have u < T since
y ≤ |j| ≤ T, so u² < uT ≤ 1/8. Therefore

    |j|/T = (1−u y)/(L+RT) ≥ 7/11,
    (u/|j|)² < yT/|j|² ≤ 11/7 < (4/3)².

This gives 1−u/j = 1+u/|j| < 7/3.

### Larger y, with y > |j|

By (1), n ≤ P/y. We must have y ≥ U |j| by (4).
Since y ≥ H(1−uy)/R, this implies R ≥ √L and
y ≥ √L−u ≥ 2T. Reverse signs. The entire range is now
[064zzj](064zzj-a-single-interval-for-the-second-return.md)
with v = u, r = a, t = T, z = y, m = n in terms of the
old positive parameters. The choice r > 0 follows from
t < 0 in the original signs.

### Original alternative for the bounded calculation

For y ≥ 5/4 reverse signs and use
§2 with u negative. In that orientation, 0 < −u z < 1.

Let y < 5/4. Use **A,D**. In the D column the C row is
positive and at most 1/u since

    L n/R ≤ T/y ≤ 1/2.

All negative entries in D have magnitude at most n and
there are none in A. The positive entries are at most
1/u. Thus we need only consider u ≤ n/(1+b² n²).

This is exactly the **B,C,E** check in the tables §5
after reversal. To verify the bounds in that check, in
the original signs take v = u and r = a, and the new
z equal to y. First

    u ≤ 1/(2b),      1/b² = RT/L < (u+5/4)/(2L) < 1.

Hence u < 1/2 and y ≥ √L−u > 1/2. For 0 ≤ n ≤ P/y
the function n/(1+b²n²) is increasing since
bP = √(PK) ≤ 1/2 < y. This justifies using the upper
endpoint n = P/y for the necessary inequality. Now
u y ≤ P. The estimate y ≥ H(1−uy)/R implies

    1 ≤ u y(2+K y²) + P y² ≤ P(2+2y²).

Thus P ≥ 8/41, and T = PL/(KR) ≥ (8/33)/(7/4) > 1/8.
Finally T ≤ 1/2 and aT < 1 so r < 8, completing the
verification of the domain.

## 7. Negative t, z = −y negative and u y > 1

The missing equality would give j = 0. Here j > 0,
R = u+y and w = (u y−1)/R. As before A,D work if
m > 0, so put m = −n. By (1), 0 < n ≤ P u.
The A column is positive. In A,D the largest positive
entry is y and the largest negative magnitude is n,
since R u > L. Thus

    n y ≥ V = 1+L n²/(RT).                                        (5)

In the C,E table the only possible positive entries lie
in the D row, and the first is larger than the second.
Indeed they are

    ρ u n/(R−n),          (n H₀−R w)/(R−n)

with difference R w(1+n/T)/(R−n) > 0. We have n < R.
Negative magnitudes are at most H₀ since H₀ > ρ/y,
H₀ > |f| and the second entry here is greater than −w.

In C compare the positive entry with ρ/y and |f|. The
latter check always works since

    R/(1+u|f|) = RT(1+a²)/(L a) > P u ≥ n.

All that remains for **C,E** to work is

    n < n₁ = R U/(U+ρ u H₀),     n < n₂ = R y/(y+ρ u).

First take 0 < u ≤ 1. Then y > 1/u ≥ u. To verify both
conditions at n = P u, note that the first entry of the
D row there is

    (R+T)u²/(L+yT).

Multiplication by H₀ gives at most (R+T)u²/T < U
since L(1+y²) = R²+(u y−1)² > R². Multiplication by
ρ/y gives less than ρ since u²(R+T) < y(L+yT), using
y > u³ and y > u.

Now take u ≥ 1. We claim

    y > y₀ = 2u + 3/(2u).

Indeed (5) gives y² ≥ 4L/(RT). If y ≤ 2u then
RT ≤ 3/4 by T < 1/(4u), impossible. For y > 2u,
n y−L n²/(RT) increases up to n = P u, since its
derivative there is y−2K u > 0. Thus

    1 ≤ P u (y−K u).

This upper bound is increasing in y,T. Also
T ≤ 5u/(20u²+4) since 2u(√L−u) ≥ 2(√2−1) > 4/5.
Check 4 of §8 gives a strict contradiction at y = y₀
even with that upper bound on T.

For 1 ≤ u ≤ 6/5 we can still use C,E at n = P u as in
the first case. Here y > y₀ > u³ and again y > u.
For the product with H₀ we use L(1+y²) > u²R².
Indeed w = u−L/R increases with y, and at y₀ gives

    (u y₀−1)/R₀ = (2u²+1/2)/(3u+3/(2u)),    R₀ = u+y₀.

Its square exceeds u²−1 throughout this range. After
clearing denominators the required difference multiplied
by 4u² is −20u⁶+8u⁴+28u²+9, positive since it is
decreasing in u² ≥ 1 and positive at u = 6/5.

Finally take u ≥ 6/5. By checks 5–8 of §8,

    n₀ = (Z P+R T)/(Z y−R) < min(n₁,n₂).

Thus if C,E fail, we have

    Z(n y−P) > (n+T)R.

Use **A,B,C**. The initial signs in the tables hold.
Indeed w y > 1 since u y²−2y−u > 0 for y ≥ y₀,
and the last display gives Z > (1+T/n)(1+u/y).
This also proves positivity of the first three products
in (2) of the tables. The fourth uses j y > P, giving
j/n > P/(n y), together with Z > 1+u/y. The fifth uses
n ≤ Pu and the last uses the displayed inequality and
y+j < R. This finishes the proof.

## 8. Polynomial checks

Run `python3 -B second_signs.py` with assertions enabled
and SymPy. The [script](second_signs.py) checks positivity
of every nonzero coefficient and both constant coefficients
of each resulting numerator and denominator. All auxiliary
variables x,k,d below are nonnegative.

1. For U j − z substitute M = (u+5/4)/(1+x),
   t = u+1/(2+2k), u = d.
2. For Δ in (2) use M = u+5/4+x, t = u+1/(2+2k), u = d.
3. For Δ take z = 5/4+d, u = −1/((1+x)z), M = z−u,
   t = 1/(2+2k).
4. For 1−P u(y−K u) in §7 use y = y₀, T = 5u/(20u²+4)
   and u = 1+x.
5. For each of n₁−n₀ and n₂−n₀ in §7 separately take the
   numerator and denominator, giving checks 5–8. Substitute
   y = y₀+d, T = 1/(4u(1+k)) and u = 6/5+x.

The term counts in numerator and denominator order are
(50,24), (115,31), (145,65), (9,9), (375,35), (473,40),
(124,20), (168,24). See the tables §5 for the separate
[interval check](witness_box.py).
