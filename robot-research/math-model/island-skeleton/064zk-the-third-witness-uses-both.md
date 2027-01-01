# The third witness uses both interiors

**Theorem, now by hand via [064zzk](064zzk-two-tests-for-the-third-witness.md).**
Type 4 in [064q](064q-witness-types.md) is impossible.
Suppose five independent real rays meet
all listed bases except F. Three blockers A,B,C are
perpendicular to distinct axes of F and D,E block none.
The projected right angles

    ABC,      BAD,      CDE

suffice for colourability in dimension three at every
size, with all perpendicularities respected.

Together with the other exclusions linked in 064q this
rules out **every right angle ABC among the blockers**.
In fact, if this right angle holds, choose witnesses at B,C
by 064q §1 and use the angle ABC at A. The proofs of
types 0–7 need just these angle equations, even if the
basis giving ABC is absent from the list.

## 1. Coordinates

Use [064zc §1](064zc-two-intersecting-witnesses.md)
and write

    A = (1,0,0),    B = (1,b,0),    C = (1,0,c),
    D = (1,b,d),    E = (1,e,f),

    f_A = (0,t,1),     f_B = (1,−1/b,t/b),     f_C = (1,1/(ct),−1/c),
    t+1/t = bc,        t,b,c > 0.

Write

    B₀ = b²,       K = c²,     H = 1+B₀,    J = 1+K,
    w = b/c,       λ = w²,     Λ = Jλ,
    V = d/c,       L = 1−V,    x = e/b,     y = f/c,
    δ = 1+be,      h = 1+KV,   σ = (1+Ky)/J,
    T = 1+e²+f²,   N = H+d².

We have V ≠ 0 since D ≠ B. If V = 1 use
[064ze](064ze-one-common-interior.md), since CAD holds.
The angle CDE gives

    x = L(y−1)/Λ,      δ = V+Lσ,      D·E = hσ.

Thus x ≠ 0 since E ≠ C. The quantities h,σ,δ are
all nonzero by nonorthogonality.

## 2. Two-star comparisons

Drop the indicated centres and retain all other
selections. Use [064m §2](064m-five-for-one-miss.md)
for two stars. We will also use the three-star test in
064ze §5, based on [064s](064s-widening-all-sectors.md).

For A,B and B,D use [064zi §1](064zi-the-last-blocker-uses-b.md),
whose first two tables do not need CBE. We recall
the comparisons. For A,B with y ≠ 0 we can ignore
the axes by [064zj](064zj-axes-are-free.md).

| Ray | α | √H β |
|:---|---:|---:|
| C | 0 | −w |
| D | w/V | 0 |
| E | wx/y | w(x−1)/y |

First-column products must exceed −1 and products
involving the rescaled second column must exceed −H.

For B,D with x ≠ 1 use f_B.

| Ray | √H α | √N β |
|:---|---:|---:|
| A | 0 | V/w |
| C | −H/w | (V−H)/w |
| E | −Hy/[w(1−x)] | [Vδ−Hy]/[w(1−x)] |
| f_B | −t | −t |

First-column products must exceed −H and products
involving the second column must exceed −N. Recall t < H/w.

### C,D when V > 0

Use f_C. Take unit directions along C, (0,1,0),
(c,0,−1). In the last two coordinates take the common
normal along (−L,√Λ) and the C transverse direction
along (√Λ,L). Write p = h/√(JN), the product of
the transverse directions. Use the same convention as
in 064zi §1 for the second transverse. Here is the
comparison in rescaled coordinates.

| Ray | √Λ α | h√Λ β/(Jp) |
|:---|---:|---:|
| A | L | LV−λ |
| B | (Λ+L)/V | B₀+L |
| E | 0 | B₀+L/x |
| f_C | between A,B | h/J times first column |

For f_C the first entry is between A,B since its
projection is a positive combination of their projections
using bct > 1, and their heights have the same sign.
The first-column products exceed −Λ, since
ΛV+L(Λ+L) = Λ+L² > 0.

Now multiply the first column by h/J. Products involving
the second must exceed −λN. The entry for A in that
column is below the scaled first one and below both
B entries. The entry for B is below its scaled first
one. Thus if

    g = λ−LV,       m = h(Λ+L)/(JV),      q = B₀+L/x,

it suffices that

    max(0,g,−q) max(0,m,q) < λN.

Useful identities are

    λN−g m = (V h−λ)(Λ+L²)/(JV),
    λN−g q = λ h−L g/x,       q = −Λσ/(1−y).                      (1)

### C,E when V < 1

Use f_C again, taking the common normal along
(√Λ,L) and C transverse along (−L,√Λ).
Here p = |1+Ky|/√(JT).

| Ray | α/√Λ | σ β/(p√Λ) |
|:---|---:|---:|
| A | 1/L | a = y/L+x/J |
| B | V/(Λ+L) | b₁ = q+V(1−x)/(Λ+L) |
| D | 0 | q = xh/(JL) |
| f_C | between A,B | σ times first column |

Again the two heights at A,B have the same sign.
Both charts follow by direct projection. For instance,
D has perpendicular component along (√Λ,L), and the
perpendicular component of E is the vector
(−L,√Λ) times −bx/L. These determine the transverses
in their planes by one more right angle, reversing as
needed to make p positive.

First-column products exceed −1/Λ by
L(Λ+L)+ΛV = Λ+L² > 0. Now multiply the first
column by σ. Products involving the second column
must exceed −T/(JΛ). Write

    a₀ = σ/L,     b₀ = σ V/(Λ+L),     D₀ = (Λ+L²)/[L(Λ+L)].

For both A and B the second entry minus its scaled
first entry has the sign of x. Also a−b₁ = y D₀.
Use these identities, with n = x/L,

    (T+JΛ a b₀)/(J D₀) = σ² + λ n [V+(B₀+K L²/J)n],
    (T+JΛ a q)L/J = Lσ−y(1−y)+L²(1−y)²/(JΛ),
    (T+JΛ a a₀)L²/[J(Λ+L²)] = σ y+B₀ x²/J,
    T+JΛ q a₀ = K(Λ+L²)(1−y)²/(JΛ)+Jσ(y−V)/L.                (2)

## 3. Negative V

Write u = −V > 0. First suppose x < 0. If y > 0
use A,B since all entries are nonpositive. Otherwise
put z = −y ≥ 0. In C,E we have

    a ≤ b₁ < b₀,      a < q,       a < a₀.

Indeed a−q = (y−Vx)/L < 0. Thus a is the minimum,
negative, and can be tested against a₀,b₀,q. The b₀
comparison follows from the first line of (2) since
n,V < 0.

If σ > 0 use B,D directly.
Since Kz < 1 and

    λ(1−x) = (H+u)z+(Λ+L)σ,

the first-column entry for E is positive or zero and
strictly below w. The negative magnitudes in either
column are at most (H+u)/w since δ < 1. Multiplying
by the first-column E magnitude gives

    H(H+u)z/[λ(1−x)] < H < N.

For the second use the identity

    λ(1−x)N−(H+u)(Hz−uδ)
        = σ[(Λ+L)N+u(H+u)(1−Ku)] > 0,

where Λ+L > H+u and N > Ku².

If σ < 0 the a₀ comparison is automatic. Failure for
q in (2) would imply

    L(Kz−1) ≥ J z(1+z) + L²(1+z)²/Λ.

Define r = L(1+z)/(Jz) and G = r+λ/z. Then

    r < u,      G < H,     G < Hr.

Indeed the first follows by discarding the last term
of the bound. For the second use L(1+z)² < Λ(Kz−1)
and J(Hz−λ) = Jz+Λ(Kz−1). For the third use Kz > 1.
Thus the A,B table passes with E entries r/w,G/w.

### Positive x

Now y > 1. For x < 1 every entry in B,D is
nonpositive. Assume x ≥ 1.

When h > 0 and u ≤ H/B₀ use C,E. The minimum
is b₀ and maximum a, since q > 0, a−q = (y−Vx)/L > 0
and a−b₁ > 0. The first line of (2) is positive
since n ≥ 1/L and

    −u+(B₀+K L²/J)/L = [B₀+L(K−u)/J]/L > 0.

Indeed if u > K then K < 1 by h > 0. Thus B₀ > 4,
u < 5/4 and Lu < 45/16 < B₀.

When h < 0 use A,B. The entries for E are r/w and G/w
where r = λx/y and 0 ≤ G < r. Now r < L/J < u,
so failure requires r ≥ H. Hence

    u > JH−1 = K+B₀J,      u > 4,      K u > K²+4J.              (3)

## 4. A,C,D sectors for large u

Both remaining cases have x ≥ 1 and u > H/B₀ > 1.
For h < 0 this follows from (3) since H/B₀ ≤ 1+K/4.

Interchange the last two coordinates. Use §5 of 064ze
with centres A,C,D, so its local parameters are c,d,b.
Prescribe f_A. In slope z = q/w use the intervals

    A [−1/Λ,J],      C [−1/Λ,1].

The width is initially critical. We will decrease the
positive endpoints proportionally after the strict checks.

The common slopes with D are 1/u and 1/L. The axis has
slope 1/(wt) < J. The prescriptions B,E have slopes
0,1/r and −1/Λ,1/L in A,C respectively. Here
r = λx/y. For h < 0 we have r ≥ H. For h > 0 we
have K < 1 and λ > 4, giving 1/r = J/L+1/(λ x) < J.

The three maps of 064ze become

    P(z) = (Hz+Ku)/(1+Ku²+B₀u z),
    W(z) = [(H−Ku)z+Ku]/(1+Ku²+B₀L z),
    J R(z) = h z+K.

Both denominators stay positive. For W at the lower end
use 1+Ku²−KL/J > 0 since u > 1.

When h > 0, W and R after P increase. The endpoint
comparisons follow from 064ze (4) since bq > d
throughout, using bw/Λ = c/J < cu, and both
common slopes are strictly inside.

When h < 0, W and R after P decrease. At the lower
end R(P(−1/Λ)) < 1 since Ku > H/Λ by (3). Also
W(−1/Λ) < J, equivalent to

    1+JKu²−2Ku−(Ku−H)/Λ > 0,

by 1/Λ < 1/B₀ ≤ K/4 < u/4. At the upper ends
W(1) > 0 and R(P(J)) > −1/Λ, the latter by

    B₀(HJ+K−K²u)+K(1+Ku²+B₀uJ) > 0.

### Projections to D

The two slopes are positive,

    z_B = H/(B₀u),       z_E = P₀/(λQ₀),
    P₀ = Hy+uδ,          Q₀ = x(1+Ku²)+Ku y−1.

Both lie below 1 since z_B < 1 and

    H Q₀−Ku P₀ = (H+Ku²)(x−1) ≥ 0.

Both have images under R inside the C interval.
Indeed h z+K < J there, and for h < 0 use

    h z_B+K = H/(B₀u)−K/B₀ > −1/λ.

Finally B,E project with positive product in D since
the denominators are positive and

    Nδ−H(D·E) = Ku P₀ > 0.

This verifies the three-star test after decreasing
the positive endpoints.

## 5. When 0 < V < 1

Use C,E if x > 0 or σ < 0. In the first case
the scaled entries are nonnegative, in the second
nonpositive. Otherwise write

    p = −x > 0,       r = (1+Ky)/(1−y) > 0,
    β₀ = V(1−B₀ V/H),      G = Λ+L−HV h/N.

Now −1/K < y < 1, σ > 0 and δ = V+Lσ lies
strictly between V and 1. We record three tests.

* **C,E.** The scaled maximum is a₀. Among second-column
  entries b₁ exceeds q. Thus by (2) it suffices to have

      r(r−1)+K L²/Λ > 0,
      L K(1+L²/Λ)+r(rL−h) > 0.                                   (4)

  For y ≥ 0 the first condition is automatic since r ≥ 1.
* **C,D.** Here q = −Λσ/(1−y) < 0. By (1) the test passes if

      λ < V h,        r h(Λ+L) < J V N.                           (5)
* **B,D.** For y ≥ 0 all entries lie in [−H/w,V/w]
  with the first column nonpositive. Thus λ > β₀ works.
  For y = −z ≤ 0 the test passes if

      λ > β₀,        Gσ > V z.                                   (6)

  Indeed use λ(1+p) = (Λ+L)σ+(H−V)z. The E entries
  are positive or zero and the second is larger. The
  first is below w by (6). The second passes against
  −H/w by

      λ(1+p)N−H(Hz+Vδ) = N(Gσ−V z).

Suppose all three tests fail.

### Small λ

When λ ≤ β₀ we have 4B₀λ ≤ H. As in 064zi §6 this
implies K > 3. Also Λ ≤ J(K+4)/16 since B₀K ≥ 4.

We claim y > 0 is necessary. Otherwise r ≤ 1 and
failure of (5) gives J V N ≤ h(Λ+L), equivalently

    JK V³+K V²+2V−1 ≤ Λ ≤ J(K+4)/16.

Consequently V < 13/28. Indeed at V = 13/28,
putting X = K−3, the left minus right extremes give

    825 X²/21952+717 X/3136+9/343 > 0.

Both inequalities in (4) now hold. For the first use
Λ ≤ J V < J/2 giving KL²/Λ > K/(2J) > 1/4.
For the second, if h < 2L the term r(rL−h)
exceeds −L by completing the square. Otherwise it is
smallest at r = 1. The bound required there is

    K−(2K+1)V+K L³/Λ > 0.

Use V ≤ 13/28 and Λ ≤ J(K+4)/16. After multiplication
by J(K+4), this leaves

    X³/14 + 15X²/28 + 1173X/686 + 521/1372 > 0.

Thus for λ ≤ β₀ we only need the case y > 0.
This will be treated in §7.

### Larger λ

Now λ > β₀. We must have y = −z < 0, since
B,D works for nonnegative y. Failure of (6)
implies Gσ ≤ V z, hence (G+V)r ≤ JV. But

    (G+V)NJ−h(Λ+L) = K(Λ+1)(Λ+L²) > 0.

Thus (5) works unless λ ≥ Vh. In that case G > L
and

    m = λ p/z = L(1+σ/z) < L+V = 1.

In particular z > V p and V+z < Λ. For the latter
use Λ−V ≥ Λ−λ = B₀ ≥ 4/K > z.

## 6. A,C,E sectors for larger λ in §5

Interchange the last two coordinates. Use §5 of 064ze
with centres A,C,E and local parameters c,−cz,−bp.
Use scaled slope s = wq. The common slopes with E are

    −m,    −L/J.

The prescribed B,D have slopes 0,V and −1/J,−L/J
at A,C. Projecting them onto the E plane gives

    s_B = zδ/(1+Kz²+p),
    s_D = [V(1+B₀ p²)+zδ]/[1+Kz²+p(1−KVz)].

Both are positive, and the representatives in this
plane have all coordinates positive. Put

    M = max(m,1/J),      Q = max(V,s_B,s_D).

Then MQ < λ. Indeed all three positive slopes are below
V+z < Λ since B₀ p = L(1−σ) < L < 1−KVz. Also
mV < λ, m s_B < λ, and m s_D < λ reduces by cancellation
to Vp < z.

Use [−M,Q] and [−M,Q/J] for the first two intervals
in this scaled chart. Prescribe f_A at w/t if w/t ≤ Q,
otherwise prescribe f_C at −wt and increase M if needed
to wt. The width remains strict. The images of s_B,s_D
under R land in the second interval since

    J R(s) = (1−Kz)s−Kz m.

The projection denominators are positive by pQ < z.
The two cross projections increase, since 1−Kz > 0.
The endpoint comparisons in 064ze (4) follow by pQ < z
and the inclusion of the common slopes. This completes
the larger-λ case.

## 7. Small λ in §5, with y > 0

Recall B₀ = b², K = c², h = 1+KV, J = 1+K,
L = 1−V, p = −x and r = (1+Ky)/(1−y). Here

    0 < V < 1,      K > 3,      B₀ K ≥ 4,      0 < λ ≤ V(1−B₀ V/H),
    0 < y < V,      p = L/[λ(r+K)],          r > 1.

Indeed (4) failing gives y < V by (2). The A,B
test has just one positive entry, on the D row.
Failure requires V H y ≤ λ(1+p) since B₀ p < 1.
Thus (4),(5) and this test give

    r(rL−h)+LK(1+L²/Λ) ≤ 0,
    J V N/[h(Λ+L)] ≤ r ≤ (H+B₀ V)/(HV−λ).                        (7)

We give two sufficient conditions for extension.
The inequalities (7) will suffice to check that their
union covers this case.

### A,B,E test

The following two inequalities suffice.

    H L > λ(r−1),
    (Λ+HL)r < (B₀+V)h + K(HV−λ)(Λ+L²)/(λr).                      (8)

Indeed use 064zi §7 with a = bp and the same centres.
The slope f/a is below H/w by the first inequality.
The denominators X,Y of that section are positive
since y < V and 0 < δ < 1. The projected slopes are
positive. To show q_C < H/w use

    (H−w q_C)X/c = H(1−y+B₀ p²)−Lσ(1−y) > 0.

To show q_D < H/w expand (H−w q_D)Y/c as in 064zi §7
and multiply by (r+K)²/r. The result is the right
side minus the left in the second line of (8).

Take M = w/H and Q = max(b/d,f/a,q_C,q_D).
Since V > λ, MQ < 1. The remaining interval choices
and checks in 064zi §7 apply verbatim, choosing f_A
or f_B as there. For the positive product in the last
plane use

    T(1+cd)−(1+cf)(δ+df)
      = B₀ p²(1+KV)+B₀ p(1+Ky)+K(V−y)(1−y) > 0.

For the hand proof, if either bound in (8) fails apply
[064zzk](064zzk-two-tests-for-the-third-witness.md), then
continue with §9. The original alternative with a bounded
rational calculation follows.

### A,C,E test

Use the following numbers.

    ξ = L/Λ,      a = L/(r−1) = λp/y,      k = 1+Ky,
    M = [1+KV(r−1−ξ)/(K+r²+Kξ)]/J,       Q = max(a,V,w/t).

The following inequalities suffice.

    a < Λ,       MQ < λ,       p(Q+L/J) < 1,
    K < 4 B₀ H,       k[V−yδ/(1+B₀ p²)]−B₀ p < Λ.                (9)

We give details because this test allows different
choices of the second interval from 064ze §5.

Use centres A,C,E after interchanging the last two
coordinates. Use scaled slope z = wq as in §6, with
u,v,g in 064ze equal to c,cy,−bp. Write

    U = 1+B₀ p²,       X = 1+Ky².

The maps from A to C and back are z/J and z, from E to A
the identity on slopes, and the other three are

    P(z) = (Uz+B₀ p y)/(X+K p y z),
    W(z) = [(U+Ky)z+B₀ p y]/[X−K p(1−y)z],
    R(z) = (kz−B₀ p)/J.

The common slopes with E are a and −L/J. Take interval
I = [−M,Q] in A. It includes a,−L/J since a < Λ gives
M > 1/J. Its physical width is below 90° by MQ < λ.
It contains f_A at w/t and the projections of B,D at 0,V.

For C and E begin with the projections of all of I, the
common normal of C,E and the projections of B,D. Call
these the initial directions in the two planes. Enlarge
each of these two intervals by the projections of the
other's initial directions. This gives invariance between
C and E by immediate return toward their common normal.
The following checks suffice.

* All initial and added directions project into I at A,
  preserving orientation. In the 064ze charts we use
  positive last coordinate.
* All initial directions in the two planes, taken together,
  have strictly positive mutual products.

Indeed projection into a plane preserves the positive
product with each initial direction already in that plane.
For two added directions in the same plane, move the
projection to the other side of the product. The immediate
return is a nonnegative combination of its source and
the oriented shared normal, by the positive product with
that normal and the contraction in 064s §3. This proves
positivity again. This verifies the widths
and thus all requirements of 064s.

### Checking projections into I

The P,W denominators for I and I/J are positive. Use
pM < y by aM < λ and pQ < 1. The maps are increasing.
P(I) stays in I by immediate return. R maps I into I
since its affine fixed point is −L/J and its slope is
between zero and one.

The C projections of B,D are −1/J,−L/J. Their W images
are −M and −L/J by substitution. For the E projections
write

    z_B = −yδ/(X+p),      z_D = [V U−yδ]/[X+p(1+KVy)].

They are in I since

    (M+z_B)(X+p)[JX+Kp(1−y)] = (X+B₀ p²)(1−y+p) > 0,
    0 < z_D ≤ V−yδ/U < V.

Here U < X+p(1+KVy) by B₀ p < 1.
For the shared normal W(−L/J) = −L/J. Here all W
denominators on negative inputs are positive, and R
preserves the last coordinate.

It remains to check W on I/J. Its lower endpoint is at
least W(−M/J), which exceeds −M since

    J X−U−Ky = K(1−y+Jy²)−B₀ p² > 0

by B₀ p² < 1/B₀ ≤ K/4. The upper endpoint W(Q/J)
is below Q if

    J X−U−Ky−K p(1−y)Q−JB₀ p y/Q > 0.

Use Q ≥ a, so the last subtracted term is at most JKy².
The remaining lower bound K(1−y)(1−pQ)−B₀ p²
is positive by p(Q+L/J) < 1.

### Checking initial products

Whenever one direction is a projection from I,
project the other back to A, using the checks above.
For the shared normal in C,E use its product against
B,D in C, positive since all the slopes are negative.

The two B,D projections in C have positive product.
In E use

    H T > H(1+Ky²) > 1+Ky ≥ δ h σ

since K < 4B₀H. For cross products the C projection
of D is the shared normal. The C projection of B at
−1/J requires R(z_B),R(z_D) < λ. These hold by
negativity for the first and (9) for the second.
This proves the A,C,E test.

## 8. Checking the scalar inequalities in §7

First suppose K ≥ 25. Put u = KV. By the discriminant
in (7),

    1+u ≥ 2√K(1−V),       u ≥ 9√K/7.

As V H y ≤ λ(1+p) we have y ≤ 1/u by B₀p < 1.
In fact V < 4/5. Otherwise

    r ≤ (1+1/V)/(1−1/u) ≤ 45/19.

But Λ+L < H and H ≤ K/4+2, the latter by 4B₀λ ≤ H.
Thus the lower bound on r in (7) exceeds

    [(K+1)/(K+5/4)] [1+K(4/5)²/(K/4+2)] > 45/19.

Use the A,B,E test. The first bound in (8) holds since

    Hp > L(1−y) K/J > y,

using y ≤ 7/45. To show q_D < H/w it suffices to have
V > 1/K+y+y². Indeed

    λ(1+p)+B₀ y²+B₀ p V y < H(1/K+y²+B₀ p y).

The sufficient bound follows from

    K(1/K+y+y²) ≤ 1+K/u+K/u² ≤ 1+7√K/9+49/81 < u.

### The bounded calculation

For K ≤ 25 use [third_witness.py](third_witness.py)
on the three variables

    3 ≤ K ≤ 25,      4/25 ≤ B₀ ≤ 29/4,      1/25 ≤ V ≤ 1.

The B₀ bounds use B₀K ≥ 4 and B₀ < K/4+1. The V
bound follows from 1+KV ≥ 2√K(1−V) at V ≤ 1/25
by contradiction.

The script uses rational bounds at every step, enclosing
square roots by integer square roots on the mesh 2⁻³².
It bisects closed intervals, permitting overlap at the
midpoint. On each box it proceeds as follows.

1. Check B₀K ≥ 4 and λ ≤ V(1−B₀V/H) using the maximum
   of a concave quadratic. Bound r from (7), using a
   relaxed quadratic with each coefficient rounded down.
   Bound HV−λ from below by multiplying H into the
   lower bound for V−B₀/(HK), clipped at zero.
2. Check (8) at the upper bound for r. Its two margins
   decrease with r. Thus if needed we can remove a
   certified initial interval, located by ten bisections.
3. On the remaining r interval check (9). Bound M directly
   and also by maximizing (r−1−ξ)/(K+r²+Kξ) with K,ξ
   replaced by lower bounds. The maximum is

       1/[2(1+ξ+√((1+ξ)²+K(1+ξ)))].

   To check M w/t < λ use
   wt ≥ 2/[K(1+√(1−4/(B₀K)))]. For the condition
   involving pQ use w/t < B₀.

The function certify returns success only on proving an
exclusion or one of the two sufficient conditions throughout.
The script raises an exception if any box remains unproved.
Run with standard Python.

    python3 third_witness.py

    1683 boxes, maximum depth 26
    {'ABE': 713, 'ACE': 249, 'BD': 329, 'bounds': 279, 'discriminant': 71, 'frame': 42}

## 9. When V > 1

Put U = V−1, so x = U(1−y)/Λ. We first give a
three-star test which disposes of two sign cases.

### A,C,D when xy ≤ 0

Write

    Z = x(1+K V²)−1−K V y,       P₀ = Hy−Vδ,
    R₀ = h P₀+B₀ Z = −hU−x[B₀U+(H+K V)Λ/U].

Suppose Z ≠ 0 and R₀/Z ≤ 0. Drop A,C,D, interchanging
the last two coordinates as in §4. Use scaled slope z = wq.
The projected slopes of B,E in the three planes are

    A      0,              y/x,
    C      −1/J,           −λ/U,
    D      −H/(KV),        P₀/Z.

All are nonpositive since h P₀/Z ≤ −B₀. The last two
map to C by R(z) = (h z+B₀)/J, again to nonpositive
slopes. They have positive product in D. Indeed the
projection denominators in that plane are b d² and bZ,
and

    Nδ−H(D·E) = −K V P₀.

Now use [−M,Q] and [−M,Q/J] as scaled intervals for A,C.
Take M large enough to include the above slopes and images,
the common slopes −λ/V,−λ/U and f_C at −wt. Then take
Q positive and sufficiently small. The maps of 064ze §5
have positive denominators, and both cross projections are
increasing. The signs in (4) there give the endpoint
comparisons since d > c and bQ/w < d−c. Thus this test
suffices.

### Negative x

Here y > 1. In A,B the sole positive entry is w/V.
The products using the E row are controlled by

    λ|x|/y < U/J,      λ(1−x)/y ≤ max(λ,U/J).

Hence failure requires λ ≥ VH. In particular KV < 1
and B₀ > 4V. We have Z < 0 so we can suppose R₀ < 0.
Thus

    1 < y < 1+hU/H < 3/2,       δ = 1−KU(y−1)/J > 0.

Use B,D. All entries lie between −3H/(2w) and V/w,
with nonpositive first column. This works since
3HV/(2λ) ≤ 3/2 < N.

### Positive x

Now y < 1. When y ≤ 0 we may assume Z ≤ 0, since
R₀ < 0. Thus

    y > −1/(KV),      x(1+KV²) ≤ 1+KV y ≤ 1.                    (10)

When 0 < y < 1 and U ≥ Λ the C,D test has no positive
entries. We can therefore assume throughout that

    σ > 0,      0 < x < 1,      U < Λ,      y < 1−x.

Write again

    r = (1+Ky)/(1−y),      G = Λ−U−HV h/N.

As in §5 the C,D test passes when

    λ < V h,        r h(Λ−U) < J V N.                             (11)

Also the E entries in B,D are both at least −H/w
since y < 1−x. The second is larger. As in (6),
the first is below w and the second passes against
−H/w if

    Gσ+V y > 0.                                                  (12)

Indeed λ(1−x)+Hy = (Λ−U)σ+V y, and

    λ(1−x)N−H(Vδ−Hy) = N(Gσ+V y).

The largest positive entry apart from E is V/w.

### When λ < V h

If (11) fails, (12) holds by the identity of §5,

    (G+V)NJ−h(Λ−U) = K(Λ+1)(Λ+U²) > 0.

Since (G+V)r > JV gives (12), it remains only to
check the entry V/w. This needs

    λ > V(1−B₀ V/H)

unless the second E entry is at least V/w. So assume
the reverse weak inequality and y ≥ V x, the latter by
comparing that entry with V/w. Thus y > 0, λ < V and

    4 B₀ λ ≤ H,    K > 3.

Failure at A,B requires VH y ≤ λ(1−x), since
0 < x/y ≤ 1/V. But then

    r ≤ (H+B₀ V)/(HV−λ) ≤ (H+B₀)/(H−λ).

Moreover (H+B₀)Λ < (H+K)(H−λ). Indeed this reduces to

    B₀²(K+3)+2B₀ < HK²+K,

which follows from 4B₀² ≤ HK and K > 3. Thus
r(Λ−U) < H+K < N. Since J V > h this gives (11).

## 10. The last range λ ≥ V h

Put s = KV. Then

    B₀ ≥ s(1+s),       B₀ ≥ 4/K > 4/s,      λ > 2V.

For the last inequality use B₀ > 2s by splitting at s = 1.
Also

    G = λ−V+H(H−V)/N > λ/2.

This is immediate for V ≤ H. Otherwise s > 4 and
λ > 5V, so G > λ−2V suffices.

Thus when (12) holds it gives the B,D test including the comparison
for V/w. We are left with y = −z < 0 and Gσ ≤ V z.
By (10),

    0 < z < 1/(KV),       m = λ x/z = U(1+σ/z) < 2U < λ.

Use A,C,E sectors as in §6, now with local parameters
c,−cz,bx. In the scaled chart with slope wq the common
slopes with E are m and U/J. The prescriptions B,D
have slopes 0,V and −1/J,U/J at A,C. At E we have

    z_B = zδ/(1+Kz²−x),
    z_D = [V(1+B₀ x²)+zδ]/[1+Kz²−x(1−KVz)].

Both are positive and strictly below Λ. Indeed δ < V
since B₀ x = U(1−σ). Both numerators are below
V+2/K by V²x < 1/K from (10). Both denominators
are at least 1−x. Finally

    Λ(1−x) > Λ−V−1/K > V+2/K

since J B₀ ≥ s(1+s)+4 > 2s+3.

The projected B,D product at E is positive since

    H T > δ² > δ(D·E).

Take M = 1/J, Q = max(m,V,z_B,z_D). This gives
MQ < λ. Use intervals [−M,Q] and [−M,Q/J] with
the same axis choice and possible increase in M as
in §6. The images of z_B,z_D under R are included by

    J R(q) = (1−Kz)q+Kz m.

The projection denominators are positive by xM < z
using mM < λ. The same bound and the inclusion of the
two common slopes give the cross projection comparisons
by 064ze (4). Both maps are increasing since Kz < 1.
This verifies the final three-star test and proves
the theorem.
