# The last blocker uses B and the second interior

**Hand theorem.** Type 3 in [064q](064q-witness-types.md)
is impossible. Suppose five independent real rays meet
all listed bases except F. Three blockers A,B,C are
perpendicular to distinct axes of F and D,E block none.
The projected right angles

    ABC,      BAD,      CBE

suffice for colourability in dimension three at every
size, with all perpendicularities respected.

We split on the signs of two overlaps and of a coordinate.
Two-star comparisons leave three kinds of cases for
which we construct sectors in three planes.

## 1. Coordinates and three two-star tests

Use [064zc §1](064zc-two-intersecting-witnesses.md)
and write

    A = (1,0,0),    B = (1,b,0),    C = (1,0,c),
    D = (1,b,d),    E = (1,e,f),

    f_A = (0,t,1),     f_B = (1,−1/b,t/b),     f_C = (1,1/(ct),−1/c),
    t+1/t = bc,        t,b,c > 0.

Write

    H = 1+b²,    J = 1+c²,   w = b/c,   λ = w²,   Λ = Jλ,
    V₀ = 1+Λ = H+λ,      V = d/c,      x = e/b,     y = f/c,
    δ = 1+be,            T = 1+e²+f²,  N = H+d².

The angle CBE gives 1+cf = Jδ, so **y = 1+Λx**.
We have δ ≠ 0, x ≠ 0 and V ≠ 0 by nonorthogonality
and distinctness.

Drop the indicated centres in each test, prescribing
the other selections and the indicated axis. Use unit
transverse directions as in
[064m §2](064m-five-for-one-miss.md). For three stars
we use [064ze §5](064ze-one-common-interior.md), based
on [064s](064s-widening-all-sectors.md).

### A,B

When y ≠ 0 use the first chart in 064zc.

| Ray | α | √H β |
|:---|---:|---:|
| C | 0 | −w |
| D | w/V | 0 |
| E | wx/y | w(x−1)/y |
| f_A | t | t |
| f_B | −1/t | −H/t |

First-column products must exceed −1 and products
involving the rescaled second column must exceed −H.
A sufficient condition is PL < 1 where

    P = w max(0,1/V,x/y,(x−1)/y),
    L = w max(−1/V,−x/y,1/H,(1−x)/(Hy)).

Use f_A when t ≤ P and f_B otherwise.

### B,D

Use the third chart in [064zg §1](064zg-the-third-witness-points-back.md)
with d general and x ≠ 1.

| Ray | √H α | √N β |
|:---|---:|---:|
| A | 0 | V/w |
| C | −H/w | (V−H)/w |
| E | −Hy/[w(1−x)] | [Vδ−Hy]/[w(1−x)] |
| f_B | −t | −t |

First-column products must exceed −H and products
involving the second column must exceed −N.

### C,E

Use the second chart in 064zg §1. The direction of E
projected to C⊥ is fixed by CBE. Put

    m = V₀ x/(Jδ),     p² = Jδ²/T,
    a = V/(V₀−V),     z = [V−m(1+c²V)]/(V₀−V).

We use this test only for V < V₀.

| Ray | α/√Λ | β/(p√Λ) |
|:---|---:|---:|
| A | −1 | −1−m |
| B | 0 | −m/V₀ |
| D | a | z |
| f_C | between −1 and 0 | same as first column |

Indeed in the last orthonormal frame of that chart E
has components √J δ, b√V₀ x, 0. Take the second
transverse along (−b√V₀ x,√J δ,0), reversing when
δ < 0 to keep p positive.

First-column products must exceed −1/Λ and products
involving the second column must exceed −1/(p²Λ).
We will use

    p²(1+m) = 1+V₀ x/T,      1/p² = 1+Jb² m²/V₀,
    (V₀−V)T [1−Λ p²(1+m) z] = (JV₀/c²)[e(e−b)+f²−df].          (1)

These identities follow by substitution.

## 2. First split when x > 0 or δ < 0

Here x,y have the same sign. Put

    r = λx/y,        s = (Jr−1)/c²,

so that 0 < r < 1, s < 1, s ≠ 0. The entries of E in
A,B are r/w and G/w, where G = r+b²s satisfies

    −λ < G < Hr.

We can assume the A,B test has failed.

### Positive V

Failure implies V ≤ λ/H since the negative entries
of C,D,E can only occur in the second column and have
magnitude at most w. If c² ≥ 5/4 use C,E. We have
m > 0 and 0 < V < 1, so a < 1/Λ. Also

    −1−m < z ≤ a

since (V₀−V)(z+1+m) = V₀+mJ(λ−V) > 0.
It thus suffices to have Λ p²(1+m) a < 1, or

    T(1−V) > Λ x V.

For negative x this is immediate. Otherwise
Λx/T ≤ (y−1)/(c²y²) ≤ 1/(4c²), and V < 1/c²,
giving the result. For **c² < 5/4** use §4 below.

### Negative V

Write u = −V > 0. For x > 0 the A,B failure gives
u ≤ r < 1/J, since G < r. Then m > 0 and all C,E
entries are nonpositive.

For δ < 0 we have 0 < s < r < 1. Use C,E again.
Here −1 < a < 0, m > 0. Only positive z could cause
failure, and (1) shows this needs df ≥ e(e−b)+f².
Thus

    e = −r/(bs),    f = −1/(cs),     u ≥ r + (r²/b²+1/c²)/s > r.  (2)

Returning to A,B, if wt < u the f_A row works since
G < Hr and wt < b². If wt > G use f_B, since G > r.
Thus in this case we can assume

    u ≤ wt ≤ G,      b⁴s² ≥ r²+λ.                                (3)

The last inequality follows by combining (2) with
u ≤ r+b²s. We finish this case in §5.

## 3. Second split when x < 0 and δ > 0

Now −1/b² < x < 0. Put

    h = δ/(1−x),        ℓ = 1−V₀ h/λ.

Then 0 < h < 1. In B,D the entries of E are

    wℓ,       wℓ+Vh/w.

In particular the first column passes since ℓ < 1,
wℓ ≥ −H/w and t < H/w.

### Negative V

Write u = −V > 0. Every negative magnitude in B,D
is at most (H+u)/w. Thus failure requires

    ℓ(H+u) ≥ N,    u < 1/c²,
    h ≤ λu(1−c²u)/[V₀(H+u)] < 1/(4c²H).                          (4)

In particular y < 0. If c² ≥ 1 use C,E. Write
k = −m = V₀(1−h)/(JHh). By (4), k > V₀/c² since
4c⁴H > JH+c². We have −1 < a < 0 and a < z ≤ k.
All entries are between −1 and k with positives
only in the second column. This works since
Λk < Jb²k²/V₀ < 1/p².

For c² < 1 use §4 with r,s defined as in §2.
Now r > 1, and

    r−1 = Hh/(λ−V₀h) ≤ Hu(1−c²u)/(V₀ N),
    1 < s < 1+1/16.

Indeed s−1 < J/(4c⁴ V₀) < 1/(4b²c²) ≤ 1/16.

### Positive V

All B,D entries are between −H/w and max(w,V/w).
Thus failure requires

    V(1−b² V/H) ≥ λ,       4b²λ ≤ H.                             (5)

This case will be finished in §§6–7.

## 4. A,C,E sectors at small c

We give one proof for both remaining cases with small c.
Write K = c² locally. Recall r = (1+Ks)/J and
e = −r/(bs), f = −1/(cs). We have K < 5/4 and
w ≥ 2/K > 8/5. The ranges are

* §2, s < 1 and 0 < V ≤ λ/H < min(1/K,w/2).
* §3, 1 < s < 17/16 and K < 1, −1/K < V < 0.

Interchange the last two coordinates. Use §5 of 064ze
for A,C,E with local u,v,g equal to c,f,e. Start
with M = Q = 1. We check all needed bounds strictly
except possibly for the prescribed axis. When t ≥ 1
use f_A and decrease M slightly. Otherwise use f_C
and decrease Q slightly. This gives MQ < 1.

Use slope z = wq in all three planes, so A,C use

    [−w,w],        [−w,w/J].

The axes have respective slopes w/t, −wt.
The common slopes with E are −r, −1/J. The prescriptions
B,D have slopes 0,V in A and −1/J,(V−1)/J in C.
These all lie inside by the stated bounds on K,V,s.

### Cross projections

Keep the map names P,W,R of 064ze, expressed in the
new slope. Write

    L = 1+Ks²,      U = Ks²+r²/λ,      Z = U−Ks.

Direct substitution gives

    P(z) = (Uz−r)/(L−rz/λ),
    W(z) = (Zz−r)/(L−Jr²z/λ),
    J R(z) = Jδ z+δ−1,
    J R(P(z)) = (Zz−Jr²)/(L−rz/λ).

Both denominators stay positive since r,r² < w.
For s < 0 or s > 1, W and R after P increase. The
signs in 064ze (4) give the needed comparisons at
the endpoints since |g| < min(|v|,|v−u|) by
r < w and 1/J < w.

For 0 < s < 1 both maps decrease. The upper bounds
at −w follow from L+Z > 0 using 2s²−s ≥ −1/8.
Both lower bounds at the opposite ends amount to

    w(L+Z/J) > r+r².

Use w ≥ 2/K and omit the positive r²/λ term in Z.
After multiplication of the difference by KJ² this
leaves

    K(K²+6K+4)s² − K(K²+5K+2)s + K²+2K+2.

Its discriminant is KJ²(K+2)(K²+2K−16) < 0.

### Projections to E

The B projection is at the CE common normal with
slope −1/J. The D projection has slope z_D with

    D₀ = L+r(s−V)/λ,
    D₀ z_D = U V−(1−s)/J,
    D₀ J R(z_D) = Z V−1+s−(J+1/λ)r².                             (6)

Here D₀ is the projection denominator after positive
rescaling by Ks²/b. We will check D₀ > 0 and

    −w < z_D < w,      −Jw < J R(z_D) < w.

These also check the positive product with the B
projection by projecting back to C.

In the second range s > 1 we have D₀ > L > U.
Thus |z_D| < w/2+1/16 < w. Since
Jδ = (s−1)/s < 1/16, we have
|J R(z_D)| < w/16+1 < w.

In the first range we have the following useful estimates.

    r s/w ≥ −1/2,       V(r/w+r²/λ) < 1/2+1/(2w),
    w−3/(2J)−1/J² > 7/10,      (1/J+1/w)²/(4Kw) < 1/3.

The third follows by decreasing K from 5/4 in
2/K−3/(2J)−1/J², the fourth by Kw ≥ 2.
In particular wD₀ > 0. Both upper bounds in (6)
follow by subtraction, using

    w−1/2−1/2−1/(2w) > 0,       1−s+KVs > 0.

For the first lower bound use

    D₀(w+z_D) ≥ w−1/J−1/2+Kws²+s(1/J+r/w) > 0,

by completing the square.

For the second lower bound, (6) gives

    D₀(w+R(z_D)) ≥ w+Kws²−1/J+s[(1−KV)/J+r/w]
                      −r²−r²/(λJ)−r/2.

When s < 0, use r < 1/J and 1/(λJ³) ≤ K²/(4J³)
≤ 1/27. Completing the square gives a lower bound
7/10−1/3−1/27 > 0.

When s ≥ 0 discard the linear term in square brackets,
use w ≥ 2/K and 1/λ ≤ K²/4. The resulting bound
multiplied by 4KJ³ is a quadratic in s with positive
constant term. Its discriminant is

    4KJ²(5K⁵+18K⁴−23K³−144K²−176K−64) < 0.

This finishes both small-c cases.

## 5. A,B,E sectors for (2)–(3)

Set a = −e > 0 and M = −f/a = w/r. Drop A,B,E
using 064ze §5 with u,v,g equal to b,−a,f. Use
Q initially equal to 1/M, then decrease Q slightly.
The common slopes with E are −M and f/(a+b).
C,D project to A at 0,−w/u₀ with u₀ = −V, and
to B at −w/H,0. Use f_B, at slope −1/t.
All these slopes are included by (2),(3).

The E slopes of C,D respectively are

    q_C = a(1+cf)/[c(1+a²)−f],
    q_D = [b(1+f²)+a(1+df)]/[d(1+a²)−fδ].                        (7)

They are negative since δ < 0, d,f < 0.
Both are at least −M. For q_C use f < 0, and for
q_D this is df ≥ a(a+b)+f² by (2). In the third
plane the representatives (−f+aq,q,1) therefore have
positive product. Under R both slopes land in the B
interval because

    R(−M) = −M/H,      R(0) = −ab M/H,     ab = r/s < b²

by (3).

P,W have positive denominators on the two intervals,
as seen at Q,Q/H. Both W and R after P decrease.
At the lower ends R(P(−M)) = −M/H and
W(−M) < 1/M by substitution. At the upper ends

    W(1/(MH))+M = [δ+M²(H−ab)]/[M(a²b²−ab+H)],
    R(P(1/M))+M = [δ+M²(H−ab)]/(MH).

The numerator is strictly positive since by (3)

    λ b² J s > (1−s)(λ+r²).

Thus all checks of 064ze §5 hold after decreasing Q.

## 6. Positive V in §3

We are left with x < 0 and δ > 0 under (5).
Put

    B₀ = b²,      K = c²,        ρ = −be,       0 < ρ < 1,
    y = 1−Jρ/K,      δ = 1−ρ,    l = 1/K,      j = B₀/H.

By (5) and b²c² ≥ 4 we have

    K ≥ max(4/B₀,4B₀²/H) > 3.

For the last inequality split at B₀ = 4/3.
Thus l < 1/3 and 4j²l ≤ 1−j.

### Applying C,E if V < 1

In the C,E table set k = −m = V₀ ρ/(B₀ Jδ) > 0.
Here 0 < a < 1/Λ and z > k/V₀. All entries are at
least −1. A positive entry k−1 can cause no problem since

    Λ(k−1) < 1+J B₀ k²/V₀ = 1/p².

Indeed the quadratic difference has negative discriminant
since Λ < 4K. The latter follows from
Λ/K = λ(1+1/K) and λ ≤ H/(4B₀) for B₀ ≥ 1,
or λ < 1/3 for B₀ < 1.

So failure requires Λ z ≥ 1/p². Substituting k gives

    V ≥ R₀ = [V₀+JB₀k²−Λk]/[V₀+JB₀k+JB₀k²/V₀]
           = [δ y+V₀ρ²/(B₀J)]/[δ+ρ²/(B₀J)].                    (8)

### A lower bound for ρ

We claim

    ρ > Λ/(H+Λ).                                                  (9)

Suppose otherwise. Put v = ρ/δ ≤ Λ/H = j(1+l).
Then y > 0 since j l(1+l) < 1.

First V > 1/2. When V < 1 we use (8). For R₀ > 1/2
we need

    1−(1+2l)v+(2V₀−1)v²/(B₀ J) > 0.

The left side decreases on the given range. Indeed
j l ≤ 1/4 by l < 1/3 when j ≤ 3/4, and by
4j²l ≤ 1−j otherwise. Thus at v = j(1+l) the positive
derivative term is at most 4l(1+jl) ≤ 5l < 1+2l.
The value at that end is

    1−j(1+l)²+j²l(1+l)(1+2l).

For j ≤ 1/2 this is positive by (1+l)² < 2.
For j > 1/2 it is at least jl(5j−2−l) > 0 by
1−j ≥ 4j²l. This proves V > 1/2.

But now failure at A,B requires

    V ≤ λ(1−x)/(Hy) = (B₀+ρ)/(HKy)
      ≤ jl(2+l)/[1−jl(1+l)],                                     (10)

using (9) reversed. Indeed P = w/V in that test and
L = w(1−x)/(Hy) since δ > 0. Combining (10) with
λ = jl/(1−j) ≤ V(1−jV) < V(1−j/2) gives

    Δ = 1−jl(1+l)−(1−j)(1−j/2)(2+l) < 0.

This is impossible. The expression increases in j and
decreases in l on these ranges. If l ≤ 1/4 then (10)
implies j > 1/[l(5+3l)] > 1/2, but Δ = 0 at
j = 1/2, l = 1/4. Otherwise j ≥ 4l/(1+4l) by
B₀ K ≥ 4. At this lower end Δ equals

    −(4l−1)(4l³+6l²−l−1)/(1+4l)² > 0.

This proves (9).

## 7. A,B,E sectors for §6

Put a = −e > 0, p = f/a, so −w < p < H/w.
Indeed p/w = K/ρ−J and the upper bound follows from
(9). Again use §5 of 064ze with u,v,g equal to b,−a,f.
We will use the two slopes (7), with denominators

    X = c(1+a²)−f,        Y = d(1+a²)−fδ.

Here X > 0 and Y > 0. For the latter use d > f,
immediate if V ≥ 1 and otherwise following from
R₀ > y in (8).

### Upper bounds for the slopes

We claim

    0 < q_C < H/w,      q_D < H/w.

For q_C use 1+cf = Jδ > 0. The upper bound follows
by expanding

    c(H−w q_C)X = b² x [(2b²c²+b²+c²)x−b²J] > 0.

For q_D with V ≥ 1 note |f| ≤ 1/c. If f > 0 this
follows by df ≤ (B₀+ρ)/H < 1 from A,B failure as
in (10). For f ≤ 0 use ρ < 1. Thus

    w q_D ≤ [B₀(1+1/K)+2ρ]/(K−1) < H,

using K > 3 and bounding the numerator in (7) by
b(1+1/K)+2a.

For V < 1, write

    S(V) = (H−w q_D)Y/c
         = H V(1+ρ²/B₀)−Hyδ−(B₀+ρ)/K−B₀y²−ρ V y.

This is increasing in V. By (8) use the identity

    S(R₀)[δ+ρ²/(B₀ J)]
        = (B₀+ρ) K[(H+Λ)ρ−Λ] ·
          [B₀(K−Jρ)²+B₀ K+Kρ²] / (B₀² K² J).

The result is strictly positive by (9).

### The intervals

Start with

    M = max(w/H,−p),     Q = max(b/d,p,q_C,q_D).

We have MQ < 1. For w/H against b/d use V > λ
from (5). For negative p against b/d use −p < w,
and against q_C,q_D use

    (1+p q_C)X = cT,       (1+p q_D)Y = (d+bp)T.

The remaining comparisons follow from the upper bounds.

When t ≤ Q prescribe f_A. Otherwise prescribe f_B and
increase M if needed to 1/t. Use the intervals
[−M,Q] and [−M,Q/H]. They include both common slopes
with E, at p and f/(a+b), since Ha/(a+b) < 1.
C,D project to the first at 0,b/d and to the second
at −w/H,0.

Both q_C,q_D lie in the first interval. For q_D
when f < 0 use q_D ≥ p, which holds since

    a(q_D−p)Y = a(a+b)+f²−df > 0.

Their images under R lie in the second since

    H R(q) = δq+(1−δ)p,      0 < δ < 1.

In the E plane the two projected prescriptions have
positive product since X,Y are positive and

    T(1+cd)−(1+cf)(δ+df) = dX+b²x² V₀ > 0.

Finally the P,W denominators are positive by
a+fq = a(1+pq) > 0 throughout. The cross projections
are increasing and the signs in 064ze (4) give the
endpoint comparisons by this same inequality and the
inclusion of the two common slopes. This proves all
checks for 064ze §5 and completes the last case.
