# The cycle forces a negative product

**Hand theorem.** In type 12 of [064q](064q-witness-types.md)
the three blockers satisfy

    (A·B)(B·C)(C·A) < 0.

The hypotheses are those of
[064zx](064zx-the-cycle-obtuse-at-the-second-blocker.md).
In particular no size bound is needed. By that theorem,
if we can orient the blockers with all products positive,
the projected angle at A is obtuse. We exclude that last
case here.

## 1. Signs and parameters

Keep the names ABD, BCD, CAE and coordinates of 064zx,
with reflections to make b,u positive. In particular

    A = (1,0,0),    B = (1,b,0),    C = (bT,u,1),
    f_A = (0,a,1),  f_B = (b,−1,a), f_C = (1+a²,b,−ab),
    D = (1,0,b n),  E = l C + (0,−1,u),
    R = b²,  P = 1/(1+R),  K = R P,
    T = (a−u)/(1+a²),  g = u+T,  w = u−R T,  n = P w.

Indeed the projected right angles give these equations
independently of signs. Now C as written has positive
projected product at A with B. It is the **negative** of
the orientation giving three positive products. Hence
T,g < 0. Put

    d = −T,       e = −g = d−u,   m = −1/a,     r = n−u = K e.

Then m > u since g = a(1+au)/(1+a²) < 0. We have

    e = (m−u)/(1+m²),      u < n < d < m,      m e < 1,
    w > u,       r < n,    0 < d e ≤ 1/4,

using g = a(1−aT) for the last bound. As in 064zx put

    L = 1+u²,       Z = L+R d²,     Δ = 1+u w,
    q = 1+R n d,   U = u²+q,       V = 1+R n²,   J = 1+n w.

In particular q > V, Z > Δ.

## 2. Changing B,D

The raw table for the two stars B,D with prescriptions
A,C,E,f_B is

                 B                       D
    A           1/n                     −n
    C            0                      −r
    E          −Δ/(J l−r)        (−r J l−V−n u)/(J l−r)
    f_B         h/P                      h,

    h = (m−n)/(1+m w),        0 < h < 1/w.

Use common normal (−bn,n,1) and transverse vectors
(−b,1,−w) and (b n²,V,−n). This gives column factors √P
and 1/√V. Thus by [064m §2](064m-five-for-one-miss.md)
products must exceed −1/P within B, −V within D and
−V/P across the two.

For l < −u/q the denominator J l−r is negative. In
column B all entries are nonnegative. It suffices that
the entries of E in B,D are respectively below V/(P n)
and V/n since the D entry exceeds −r. These conditions are

    −l > (u−K n)/V,        −l > u/q,

and the first follows from the second since
u V−(u−K n)q = K n(q−u e) > 0.

At the other end, the test passes whenever

    l > 1/w,        l > l_D = (1+R n r)/(V w−r).               (1)

Indeed J l−r > 0 and the entries of E are negative.
The two inequalities give exactly that they exceed
−w and −V w respectively. In B the largest positive
entry is 1/n and in D it is h < 1/w. This proves all
the required product bounds. Both thresholds in (1)
are below 1/u since V w−r = u+R n J and J > u r.

## 3. Changing C,E

Use the C,E table of 064zx §2 for either sign of l.
Here g/a = m e < 1.

* For −u/q ≤ l < 0 the largest entry is at A in column E.
  Indeed B in E exceeds B in C which is Z/Δ > 1, but
  subtracting the entry of A from B in E gives
  Z(1+u/l)/Δ < 0. The smallest entry is at D in E.
  Within C the same identity U Δ−R u n Z = L J as in
  064zx gives strict positivity after projection.
  For the overall extremes it suffices to check
  A·π_E D > 0, or

      U l² + R d n u l + L > 0.

  This holds since the middle term is greater than −u².

* For 0 < l ≤ 1/u the smallest entry is at A in E.
  In that column the differences B minus A and D minus
  A are Z(1+u/l)/Δ and n Z(1−u l)/(U l).
  The largest entry is at B in C. Testing these two
  extremes shows failure requires

      R d Z l ≥ Δ(Z l²+L),        (R d)² Z ≥ 4L,               (2)

  where the latter follows by AM–GM and Δ > 1.

Thus only positive l ≤ 1/u remains.

## 4. Changing A,B,C

Use [064zj](064zj-axes-are-free.md) and
[064zf](064zf-three-projections-suffice.md) with D,E
prescribed, in the notation of 064zx §4. We claim that
this works whenever

    r l < P+u².                                                  (3)

Indeed H₁,H₂,H₃ have positive products, as do D,E with
these normals. With X = π_A E, Y = π_B E and W = π_C D,
the three other checks are

    X·H₁ = 1+u w+(w−u)l > 0,       Y·H₂ = P+u²−r l > 0,
    W·H₃ = b P(w−g/Z) > 0.

Use the same six products as in 064zx. The formulas for
X·Y, X·W, Y·W, Y·π_A W and X·π_B W are positive directly
since g,T < 0 and u l ≤ 1. For clarity the last is

    X·π_B W / b = n u + d(U/Z)l + P(J/Z)(1−u l).

The remaining test is

    X·π_C Y = L−K(1+e l)(1−d Δ l/Z) > P+u²−r l > 0.

This proves the claim.

## 5. The short interval left between tests

We now have

    (P+u²)/r ≤ l ≤ l_D,

since the left endpoint exceeds 1/w. This interval can
be nonempty, and (2) may also hold there. It gives

    P r ≥ V n−r(1+R n r) = u(1+R n(n+r)) > u,
    w l ≤ w l_D = 1+(r−R n u w)/(V w−r) < 1+1/R = 1/K.

Consequently u < P K e, e ≤ 1/2, d < 5/8 and R > 2.
For the last implication, if R ≤ 2 then
(R d)² Z/L ≤ (5/4)² (1+2(5/8)²) < 4, contrary to (2).

Drop A,C,D keeping B,E,f_A. Reflect both the first and
last coordinates, so

    D = (1,0,b n),      C = (b d,u,−1),       B = (−1,b,0).

Use the interval argument of
[064zv §2](064zv-the-cycle-with-two-acute-angles.md)
with slopes measured as last coordinate over second.
Take the intervals

    I_A = [−M,N],       I_D = [−M,N/V],
    M = max(n/V, e/(1+d w)),   N = max(m, (q l+u)/(1−u l)).

Here u l < P²/K since u < P r < P n and w l < 1/K.

We check M N < 1. First m n < m K(1+P)e < 1 and
m e < 1. For the other endpoint use n l < P/K,
e l < P/K², q/V ≤ d/n < 1/K and q ≤ 1+d w.
Both n u and e u are below 5/64 since u < P K e
and n < d < 5/8. Hence

    M (q l+u)/(1−u l) < (P/K²+5/64)/(1−P²/K) < 1,

using P < 1/3, K > 2/3.

The slopes of B,E,f_A after projection at A are respectively
0, (l+u)/(1−u l), m. At D they are n/V,
(q l+u)/(V(1−u l)), m/V. These fit since N ≥ m > n > u.
At C the projection of E is the common normal with A,
f_A is already in A⊥, and the projection of B has slope
−e/(1+d w) in I_A.

For completeness the two maps from A⊥ and D⊥ to C⊥
have slope functions, for c = 0,n respectively,

    ((u²+R d²−R d c)x+u)/(1+R d²+u(1+R d c)x).

The denominators are positive by u M < 1 and n < d.
Each is increasing and moves x toward the fixed point
u/(1+R d c) within its own interval, since the sign of
the change is the sign of (1+u x)(u−(1+R d c)x).
The fixed points are the common normals and fit since
q > V. The maps back preserve slope for A and have slope
((d−n)x+n u)/(d V) for D, taking I_A to I_D.
Between A and D the maps divide by V and preserve slope
respectively.

Generate the sector in C⊥ from the two interval images
and the projected B. Each generator returns into both
intervals. Thus each has positive product with all generators
coming from the intervals, by projecting back with positive
second coordinate. There is only one further generator.
Strict acuteness and projection closure follow as in 064zv.
The extension theorem of [064s](064s-widening-all-sectors.md)
finishes the proof.
