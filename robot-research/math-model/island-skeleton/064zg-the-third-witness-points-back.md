# The third witness points back to the intersecting pair

**Hand theorem.** In [064q](064q-witness-types.md),
type 2 is impossible. Suppose five independent rays meet
all listed bases except F in a real three-dimensional
system. A,B,C block different axes of F and D,E block none.
The projected right angles

    ABC,     BAD,     CBD

suffice for colourability, with all perpendicularities
respected. This holds at every size and leaves the other
interior E free.

## 1. Parameters

Use [064zc §1](064zc-two-intersecting-witnesses.md)
for the first two angles. Take

    A = (1,0,0),    B = (1,b,0),    C = (1,0,c),
    D = (1,b,d),    E = (1,e,f),

    f_A = (0,t,1),     f_B = (1,−1/b,t/b),     f_C = (1,1/(ct),−1/c),
    t+1/t = bc,        t,b,c > 0.

Write

    H = 1+b²,    J = 1+c²,   w = b/c,   λ = w²,   Λ = Jλ,
    V = 1+Λ = H+λ,       W = JH+V,       x = e/b,     y = f/c.

The third right angle gives JH = 1+cd, hence d = cV.

For each test drop the indicated centres and prescribe
the remaining selections and the indicated axis. Use
[064m §2](064m-five-for-one-miss.md) to fill two stars
and [064ze §5](064ze-one-common-interior.md), based
on [064s](064s-widening-all-sectors.md), for three.

### First test, A and B

For f ≠ 0 put

    P = w max(1/V,x/y,(x−1)/y),   L = w max(−x/y,1/H,(1−x)/(Hy)).

As in 064zc (1), if PL < 1 use f_A when t ≤ P
and f_B otherwise. Indeed the only changes to the first
table there are that the D row is w/V,0, and the E row
is wx/y,w(x−1)/y. We assume throughout that this test
has failed or f = 0.

### Second test, C and D

Prescribe f_C. Put S = 1+Λx−y. For S > 0 set

    a = (x+y−1)/S,       z = [x+y−1−m(1+c²y)]/S,
    n = 1/(JH),           m = Vn.

Use unit transverse directions and unit common normal
as in 064m. The transverse product is
p = √J H/√N where N = H+d² = JH²+b²V.
Here are the component ratios α,β after rescaling.

| Prescription | α/√Λ | β/(p√Λ) |
|:---|---:|---:|
| A | −1 | −1−m |
| B | 0 | −n |
| E | a | z |
| f_C | between −1 and 0 | same as first column |

To verify the table use unit coordinates along C,
(0,1,0), (c,0,−1). In these coordinates the common
normal is along (0,√Λ,1) and the C transverse direction
is along (0,1,−√Λ). The centre D has coordinates
√J H, b√V, 0 along the unit directions of C, this
transverse and the common normal respectively. So the
D transverse is proportional to (−b√V,√J H,0) in that
last frame. For f_C the sign uses btJ/c > 1 by bct > 1.

Products in the first column must be above −1/Λ.
Mixed and second products must be above −1/(p²Λ).
If a,z ≤ 0 this is immediate. If z lies between −1−m
and a, with a positive, it suffices to have

    a < 1/[p²Λ(1+m)] = [1−V/(HW)]/Λ.

Indeed a is then the maximum, and this bound is below
1/Λ. Since 1−Λa = V(1−y)/S the test becomes

    HW(1−y) > S.                                                  (1)

### Third test, B and D

Prescribe f_B. In the B,D planes take common normal
along (−b,1,0) and transverse directions along (0,0,1)
and (−d,−bd,H). For x ≠ 1 this gives the following
table, with N as above.

| Prescription | √H α | √N β |
|:---|---:|---:|
| A | 0 | V/w |
| C | −H/w | w |
| E | −Hy/[w(1−x)] | [V(1+b²x)−Hy]/[w(1−x)] |
| f_B | −t | −t |

First-column products must exceed −H. Products using
the second column must exceed −N, as the transverse
product is √(H/N). Recall t < bc < H/w.

## 2. A three-star test dropping A,C,D

For x ≠ 0 the following conditions suffice.

    −1/c² ≤ y/x < b²,       −J/c² ≤ (y−1)/x < b²,                (2)
    q = [Hf−d(1+be)]/[e(1+d²)−b(1+df)] < 0,                      (3)
    J²H²(x−1)+b²S has the weak sign of the denominator in (3).   (4)

Here the denominator must be nonzero and either weak
sign permits zero in (4).

To prove the test, interchange the last two coordinates.
Use §5 of 064ze with centres A,C,D, so its local u,v,g
are c,d,b respectively. Use

    M = 1/(bc),        Q < bc sufficiently close to bc.

The first two intervals are [−M,Q] and [−M,Q/J].
The common slopes with D are −b/d, −b/(d−c). Both
are included since b/(d−c) = 1/(Jw) < M.
The denominators for projection to D are positive by
bQ < d−c. Both cross projections pass by the signs (4)
of 064ze and monotonicity.

Prescribe f_A at slope 1/t in the first plane.
B projects at slopes 0 and −1/(Jw), and the projections
of E are included by (2). In the third plane the B,E
slopes are

    q_B = −H/(bd),      q_E = q.

The map to the second plane is R(z) = [(1+cd)z+bc]/J.
By substitution,

    1+bc R(q_B) = b²/[J(c²+b²J)] > 0,
    1+bc R(q_E) = b[J²H²(x−1)+b²S]/[J(e(1+d²)−b(1+df))].

Thus both images lie in [−M,Q/J], using strict
negativity of both slopes for the upper end.
Since R fixes −b/(d−c) and has slope above one, both
slopes themselves are in [−M,Q].
Finally in the third plane use representatives
(−b−dz,z,1). The product at q_B,q_E equals
−(d/b+H/(bd))q_E > 0. This verifies the test.

## 3. Nonnegative x

### When x ≥ 1

Use the A,C,D test. Failure at A,B requires

    −λx/V ≤ y ≤ λx/H.                                            (5)

Indeed for positive y the only possible failure is
λx/H ≥ y. For negative y the positive maximum is w/V.
Now λ/V < 1/c² and λ/H < b² by bc ≥ 2. This gives
(2). The numerator in (3) is negative since
Hy ≤ λx < b²Vx. The denominator equals

    b[x−1+c²V(Vx−y)] > 0.

Also S > 0, giving (4).

### When 0 ≤ x < 1

For y ≤ 0 the C,D test has S > 0 and a,z ≤ 0, since
the numerator of z is x−1−m+ny. For y > 0 failure
at A,B requires

    y ≤ max(λx/H, λ(1−x)/(HV), √(λx(1−x)/H)).

If y ≤ 1−x again the C,D entries are all nonpositive.
Otherwise we must have y ≤ λx/H. In particular x > 0
and S > 0. Here a > 0 and −1−m ≤ z ≤ a, as

    S(z+1+m) = [1+Λ(1+m)]x−(1+m−n)y > 0.

Thus we can assume (1) fails, giving

    1−Λx/(HW−1) ≤ y ≤ λx/H.                                     (6)

Again (2),(3) hold. For (2) use Λ/(HW−1) < 1.
For the numerator in (3) use Hy ≤ λx < b²Vx.
The denominator is positive since (6) gives

    x ≥ 1/[λ/H+Λ/(HW−1)] > 1/V,
    c²V(Vx−y) ≥ c²V(V−λ/H)x > c²(V−λ/H) ≥ c²H > 1.

If (4) holds this finishes the case. Otherwise

    c² < 1/4,      b² > 16,      x < 1/3.                        (7)

Here are details of this estimate. Put B₀ = b², C₀ = c².
Divide the expression in (4) by x, insert the upper bound
on 1/x from (6) and use y/x ≤ λ/H. This gives a lower
bound

    HJ [H³C₀²J²−B₀²(J²+C₀²)−B₀C₀J] / [C₀²(HW−1)].

For negativity we need

    (B₀+3)C₀² < 1+C₀²+C₀/B₀ ≤ 1+(5/4)C₀²,

using B₀C₀ ≥ 4. Thus B₀C₀² < 1 and C₀ < 1/4.
Finally (4) failing gives

    x/(1−x) < J²H²/[B₀λ(J−1/H)] < 2C₀ < 1/2,

using S ≥ λ(J−1/H)x, H/B₀ < 17/16 and J < 5/4.

Now use B,D. The first column is nonpositive with
magnitudes at most w/2 by H/λ < 1/2 and
Hy/[w(1−x)] ≤ wx/(1−x). The E entry in the second
column is positive since Hy ≤ λx. All positive entries
are at most VH/w, using x < 1/3. This gives products
above −N since HV/2 < c²V².

## 4. Negative x

Write x = −r with r > 0. Failure at A,B implies

    y ≤ max(λr/V, λ(1+r)/(HV))          if y > 0,
    −y ≤ λ(1+r)/H                       if y ≤ 0.                (8)

At y = −λ(1+r)/H the E entry of the B,D first column
is w. Its product with the C entry is −H, giving another
projected right angle BCE. Thus ABC, BCE, CBD hold and
[064x](064x-two-reciprocal-blockers.md) applies directly.

If r ≥ 1/b² and y > 1−b²r, the A,C,D test works.
Indeed y ≤ r/c² by (8), using 1+1/r ≤ H, giving (2).
The numerator in (3) is positive by

    Hy > H(1−b²r) ≥ V(1−b²r)

and its denominator is negative by Vr+y > 0.
Also S < 0, proving (4).

If S > 0 we have y < 1 and both a,z negative in
the C,D test. This leaves

    S ≤ 0,      with y ≤ 1−b²r if r ≥ 1/b².                      (9)

In particular for positive y we have r < 1/b² and
0 < y ≤ 1/(c²V) < 1/4 by (8).

### When b ≥ 1

Use B,D. If y ≥ 0 the first column is nonpositive
with magnitudes at most H/w. The E entry in the second
column is at least −H/w for positive y, and the same
holds at zero since (9) then requires r ≤ 1/b².
All positive entries are at most V/w. This works since

    HV/λ < c²V² < N

by V > H/b².

If y < 0, the E entry in the first column is positive
and strictly below w by (8) and the equality case
already handled. The first-column products therefore
pass. The E entry in the second column is

    [V(1−b²r)−Hy]/[w(1+r)].

For the lower bound note y ≤ 1−b²r in both ranges
of r by (9). Thus this entry is at least
λy/[w(1+r)] ≥ −λw/H. For the upper bound use
1−y ≤ Λr from (9), giving

    V(1−b²r)−Hy ≤ (V−y)/J ≤ V(1+r).

The only extra comparison needed is λV/H < N, which
holds by λ < V and c²H > 1.

## 5. The remaining range with b < 1

We now have c > 2. Write

    e = −a₀ = −br,      δ = 1−ba₀.

By (9) we have δ ≤ (1+c²y)/J. Also δ ≠ 0 since
B,E are nonorthogonal. We use

    |δ| < 2/5,     |f| < 2/3,
    if δ > 0 then a₀ > 3/5 and |f| ≤ 1/2,
    if δ < 0 then a₀ > 1/b,    f < 0,    |δ| ≤ |f|/c.             (10)

Indeed if δ > 0, then r < 1/b² and (8) gives
−1/c² ≤ y ≤ 1/(c²V). Hence δ < 2/J, proving the
bounds. If δ < 0, (9) gives y ≤ δ. Write F₀ = |f|.
By (8),

    |δ| ≤ F₀/c,     F₀ ≤ (1+|δ|/H)/c,

so F₀ ≤ 1/[c(1−1/(c²H))] < 2/3.

Drop A,B,E using §5 of 064ze, with local u = b,
v = −a₀ and g = f. Set Q = 1. When t ≤ 1 prescribe
f_A and set M = 9/10. Otherwise prescribe f_B and
set M = max(9/10,1/t). The intervals are thus

    A [−M,1],        B [−M,1/H].

They include the axis in its own plane and contain
the common slopes with E, at f/a₀ and f/(a₀+b).
For positive f use fH < a₀+b. For negative f use
|f|/a₀ < 9/10 by (10). The prescribed C,D have
slopes 0,w/V in A and −w/H,0 in B.

The projection denominators from A,B to E are

    1+a₀²+a₀fq,       1+a₀²+(a₀+b)fq.

Both are positive by |q| ≤ 1 and (10), using
(2/3)(a₀+1) < 1+a₀².

### Projecting C,D to E

The two slopes are

    q_C = a₀(1+cf)/[c(1+a₀²)−f],
    q_D = [b(1+f²)+a₀(1+df)]/[d(1+a₀²)−fδ].

Both have magnitude below 7/10. For q_C use
|1+cf| ≤ 2 if f ≥ 0 and |1+cf| ≤ max(1,c|f|)
otherwise. For q_D use d ≥ cH ≥ 4, so the denominator
exceeds (9/10)d(1+a₀²). For positive f use df ≤ 1
by (8),(9), giving numerator at most 5/4+2a₀.
For nonpositive f the numerator magnitude is at most
max(13/9+a₀, a₀d|f|).

Thus q_C,q_D are in the A interval. Their images in B
are (δq+bf)/H and are in the B interval since

    (2/5)(7/10)+2b/3 < min(1,9H/10).

Finally their product in E is positive. Indeed both
projection denominators above are positive and

    (1+a₀²+f²)(1+cd) > (1+cf)(δ+df)

by expanding, using |δ| < 2/5 and
|f|/c+(2/5)|f|/d < 1.

### The two cross projections

Use P,W,R of 064ze §5 for A to E, B to E and E to B.
When δ > 0 both W and R after P increase. The signs in
064ze (4) give the bounds at opposite endpoints by
a₀ > |f| and the inclusions of the two common slopes.

Suppose δ < 0. By immediate return P(q) belongs to the
A interval. Thus R(P(q)) has magnitude at most

    (|δ|+b|f|)/H ≤ b/H ≤ 1/2,

using 1/c ≤ b/2. For W the numerator is
(δ+f²)q+a₀ f. Its magnitude is at most 4/9+2a₀/3.
Since f < 0 and (a₀+b)/H ≤ a₀, the denominator
is at least 1+a₀²−2a₀/3. Hence

    |W(q)| ≤ (4/9+2a₀/3)/(1+a₀²−2a₀/3) ≤ 5/6

by a₀ ≥ 1. This lands in the A interval and completes
all checks for 064ze §5, proving the theorem.
