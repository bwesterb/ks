# A witness meeting two others with one common interior blocker

**Hand theorem.** In [064q](064q-witness-types.md),
type 0 is impossible. Suppose five independent real rays
meet all listed bases except F. Three blockers A,B,C
are perpendicular to distinct axes of F and D,E block none.
The projected right angles

    ABC,     BAD,     CAD

suffice for colourability, with all perpendicularities
respected. The other interior E is unrestricted.

The most useful short construction is §3, which fills three
stars at once for a range of positions of E on one side
of the common witness. All arguments have no size bound.

## 1. Coordinates and tests

Use [064zc §1](064zc-two-intersecting-witnesses.md),
so by the three right angles

    A = (1,0,0),    B = (1,b,0),    C = (1,0,c),
    D = (1,b,c),    E = (1,e,f),

    f_A = (0,t,1),     f_B = (1,−1/b,t/b),     f_C = (1,1/(ct),−1/c),
    t+1/t = bc,        t > 0.

By exchange take 0 < b ≤ c. In particular c² ≥ 2.
If e = b or f = c we can use 064zc with different
interior blockers at B and C. Write

    H = 1+b²,    J = 1+c²,    N = 1+b²+c²,
    w = b/c,     λ = w²,       Λ = Jλ,
    x = e/b,     y = f/c.

In each construction drop the indicated centres and
retain the other selections, prescribing also the indicated
axis. Use [064m §2](064m-five-for-one-miss.md) to fill
a pair of stars and [064s](064s-widening-all-sectors.md)
for three.

**Test A,B.** For f ≠ 0 take

    P = max(w,e/f,(e−b)/f),    L = max(−e/f,w/H,(b−e)/(Hf)).

If PL < 1 use f_A when t ≤ P, and f_B otherwise.
This follows as in 064zc (1), with the entries for E
now e/f, (e−b)/f. For A,C exchange b,c and e,f.

**Test C,D.** Use f_C. Take the chart of the second
test in 064zc §1, with D in the role of the dropped
interior. Here is the full table of rescaled ratios.

| Ray | √J α | √N β |
|:---|---:|---:|
| A | 0 | w |
| B | −Jw | −bc |
| E | −Jw x/(1−y) | w−Jw(x−y)/(1−y) |
| f_C | −1/t | −1/t |

First-column products must exceed −J. All products involving
the second column must exceed −N. Recall 1/t < bc < Jw.
For B,D exchange b,c and e,f.

## 2. Between A and B in the second coordinate

Assume 0 ≤ e < b. We can assume the A,B test fails
when f ≠ 0. If f ≤ 0 the C,D first column is nonpositive
and all entries lie in [−Jw,w], so Λ < N suffices.

For f > 0, failure in A,B gives

    f ≤ max(we/H,w(b−e)/H,√(e(b−e)/H)) ≤ 1/2.

Here b²/(cH) ≤ b/H ≤ 1/2. If x ≥ y, use C,D.
The first column is nonpositive and all entries lie
in [−Jw/(1−y),w]. We have y < 2/5 and

    N/Λ = 1/λ+c²/J ≥ 5/3.

If y > x, the A,B maximum P is w, so failure implies

    y ≤ λ(1−x)/H,        x+y ≤ 1.

When c² < b²H use B,D by exchanging in the C,D table.
The first column is nonpositive and all entries then
lie in [−H/w,1/w], with H/λ < N.

For c² ≥ b²H we have λ < 1/2. Indeed if b ≥ 1 use
λ ≤ 1/H, with equality at 1/2 impossible by bc ≥ 2.
If b < 1 use bc ≥ 2 directly. Apply C,D.
The first column is nonpositive and all entries are
at least −Jw and at most

    w(1+c²y)/(1−y) ≤ w(1+b²/H)/(1−λ/H) < 2w.

This works since 2Λ < N.

## 3. Negative e with f < c

Write e = −a with a > 0. Unless the A,B test works
we have

    f ≤ max(wa,w(b+a)/H)       if f > 0,
    |f| ≤ w(b+a)/H             if f ≤ 0.                          (1)

These follow by substitution into P,L. Drop B,C,D
and prescribe A,E,f_B. Use directions

    U = (b,−1,0),    V = (c,0,−1),    Y = (0,1,0),    Z = (0,0,1).

For a number l between t and bc put

    z = Hl/(N+bcl),     m = 1/(bc/J−z).

As l increases to bc, z increases to bc/J and m tends
to infinity. Use the intervals

| Plane | Directions |
|:---|:---|
| B | B(q) = U−qZ for −l ≤ q ≤ H/(bc) |
| C | C(q) = V−qY for 0 ≤ q ≤ m |
| D | from V to U−zV in their positive cone |

The endpoint products are H(1−l/(bc)), J, bc−Jz,
all positive. The BD and CD common normals are U,V.
The BC one has slopes w and 1/w, included for l near bc.

The maps from B to C and back have formulas

    B to C     J/(bc+q),     C to B     H/(bc+q).

They land inside since J/(bc−l) ≤ m by Jz ≥ l.
Project B(−l) to D to get the endpoint U−zV.
Project this to C to get C(m). At the other end V
projects to B(H/(bc)). These three endpoint relations
and the contractions on immediate returns check the
other maps. As in 064s, the images of endpoints suffice.

The projections of A are U,V and a positive combination
of U,V. The axis is B(−t). For E the slopes at B,C are

    −Hf/(b+a),     Ja/(c−f).

The first is at most w ≤ H/(bc) by (1), and is strictly
above −bc. Indeed for f ≤ wa with f positive we have

    Hf/(b+a) ≤ Hf/(b+f/w) < bcH/(b²+c²) < bc

using f < c. The other bound in (1) gives Hf/(b+a) ≤ w.
The C slope is finite and positive. Finally the projection
of E to D is proportional to

    αU+βV,     α = b(1+cf)+Ja,      β = c(1−ba)−Hf.

We have α > 0 by (1), since bc|f| ≤ b²(b+a)/H
when f ≤ 0. Also Jβ+bcα = N(c−f) > 0.
Thus β/α > −bc/J. Taking l sufficiently close to bc
gives every required inclusion.

## 4. Reduction for the two outer cases

Here are the only ranges left by the two-star tests.

**When e > b**, we may assume

    Λ ≤ 1,      b < 1,     c > 2,
    either  0 ≤ f/e ≤ w/H   and e > 2b,
    or     −w < f/e < 0     and be ≥ c².                        (2)

For f > 0, failure in A,B implies f/e ≤ w/H. If Λ > 1
the A,C test works since (f−c)/e > −1/w. This also
applies at f = 0. So b < 1 and c > 2. If e ≤ 2b,
then y ≤ 2b²/(Hc²) < 1/4. Use C,D, where the first
column is nonpositive and all entries are between
−8Jw/3 and w. Indeed x ≤ 2 and x > 1. We have
8Λ/3 < N since Λ ≤ 1 and J > 5.

For f < 0, failure in A,B implies f/e ≥ −w. In C,D
the first column is nonpositive. If f/e = −w then
y = −λx and

    Λx/(1+λx) < J,      Λ(1+λ)x/(1+λx)−λ < J(1+λ)−λ = N.

These check the products against w. For f/e > −w
we need only consider Λ(x−y)/(1−y) ≥ N, otherwise
C,D still works. Hence x ≥ N/Λ and be ≥ c².
Now A,C works if Λ > 1 since (c−f)/e ≤ 2w < Jw.

**When e = −a < 0 and f > c**, we may assume

    f/a ≤ w,     c² ≥ b²H,      λ < 1/2,
    with Λ ≤ 1 if f/a < w.                                       (3)

Indeed if f > wa the A,B test works since w(b+a)/f
is below w²+1 ≤ H. If f < wa, A,C works when Λ > 1,
as (c−f)/a < 0 with magnitude below w.
Finally if c² < b²H use B,D. After exchange in
the C,D table the E entries are

    −Hf/(b+a),      −[Hf+c(ba−1)]/(b+a).

Both are negative by ba ≥ cf > c². Their magnitudes are
below Hw and Hw+bc respectively, and the sole positive
entry is 1/w. Use H/λ < N and (Hw+bc)/w = N.
The last bound on λ follows as in §2.

## 5. A common interval test for (2) and (3)

Here the letters u,v,g are local to the test. Use three
centres in some orthonormal coordinates

    I = (1,0,0),    II = (1,u,0),    III = (1,v,g),     h₀ = 1+u².

In the corresponding planes use the representatives

    I(q) = (0,q,1),     II(q) = (−uq,q,1),     III(q) = (−g−vq,q,1).

The projection maps are as follows.

| Map | Output slope |
|:---|:---|
| II,III to I | q |
| I to II | q/h₀ |
| III to II | R(q) = [(1+uv)q+ug]/h₀ |
| I to III | P(q) = [(1+g²)q−vg]/[1+v²−vgq] |
| II to III | W(q) = [(1+g²+uv)q−vg]/[1+v²−g(v−u)q] |

Take the first two intervals to be

    I [−M,Q],      II [−M,Q/h₀],     M,Q > 0,    MQ < 1.

Suppose they contain their respective common normals
with III, at −g/v, −g/(v−u). Their widths qualify and
their mutual projections are inside. Suppose the prescribed
axis belongs to one of these intervals and the two other
prescriptions project inside both.

Use for III the smallest slope interval containing the
images under P,W and the two projected prescriptions.
Check positive denominators for P,W. It remains to check

* W lands in I, and R after P lands in II,
* both projected prescriptions at III land in I,II when
  projected back,
* the two projected prescriptions, oriented with positive
  last coordinate in III, have positive product.

Indeed immediate returns from III are covered by contraction.
This proves invariance. The III width follows from the last
check if the endpoints come from the prescriptions. If an
endpoint comes from P or W, project the other endpoint
back to the corresponding interval, as in 064zc §4.
We then have all requirements of 064s.

The maps P,W have derivatives of signs + and sign(1+uv).
Two useful signs, by subtraction, are

    W(q)−q           has sign of (gq−v)((v−u)q+g),
    R(P(q))−q/h₀     has sign of (g+vq)(u+gq−v).                 (4)

## 6. Case (2)

Use §5 with centres A,B,E, so u = b, v = e, g = f.
Start with

    Q = w,                    M = 2      for f ≥ 0,
    Q = max(w,−Hf/(e−b)),    M = 1/2    for f < 0.

Then MQ < 1. Indeed w < 1/2. For f < 0 we have
b/e ≤ b²/c² < 1/4 and −f/e ≤ w, so Q < 4/3.
If t ≤ Q prescribe f_A, otherwise prescribe f_B and
increase M if needed to 1/t. This preserves MQ < 1.

The common slopes −f/e, −f/(e−b) are included. For
f ≥ 0 use f/e ≤ w/H and e > 2b, and for f < 0
use the choice of Q. In both cases fq < e−b throughout
the first interval, by the strict width and the common
slope for II. Hence both denominators are positive.
Both comparisons in (4) are nonnegative at the lower
end and nonpositive at the upper end of the respective
source intervals. This checks the first bullet by monotonicity.

The prescribed C,D have slopes 0,w in I and −w/H,0 in II.
Write

    L = c(1+e²)−f,     T = c(1+e²)−f(1+be).

Their projected slopes in III satisfy

    q_C = −e(1+cf)/L,      H R(q_C) = [bcf−b(e²+f²)−cef−e]/L,
    q_D = [b(1+f²)−e(1+cf)]/T,
    H R(q_D) = (b−e)(1+be+cf)/T.

For f ≥ 0 we have f ≤ e/4 and cf ≤ e/2 since
b/H ≤ 1/2. Hence L,T ≥ c(1+e²)/2. Both R values
are nonpositive. Their magnitudes are below 2. Indeed
both numerators are bounded in magnitude by

    b(e²+f²)+cef+e ≤ (5/4+1/2+1/2)(1+e²),

and Hc ≥ 2bc ≥ 4. Both q values are nonpositive,
using bf ≤ ec.

For f < 0 we have −cf ≤ be and |f|/e < 1/2.
Again both R values are nonpositive. Their magnitudes
are below 1/2, since L,T ≥ c(1+e²), Hc ≥ 4 and the
numerator magnitudes are at most

    b(e²+f²)+e ≤ (5/4+1/2)(1+e²).

In either case R fixes −f/(e−b) and has slope above
one. Thus q_C,q_D are also in the first interval.
Finally C,D project with positive product in III since

    (1+e²+f²) C·D − (C·E)(D·E)
      = c²(1+e²)+e²+f²−2cf−be(1+cf) > 0.

For f ≥ 0 use cf ≤ e/2 and for f < 0 discard the terms
involving −cf. This proves case (2).

## 7. Case (3)

Rotate to unit coordinate directions along C, (0,1,0),
(c,0,−1). Drop C,D,E in that order. The centres of §5
now have

    u = b/√J,      v = −m = −a√J/(1+cf),      g = −h/c = (c−f)/(1+cf).

Here 0 < h < 1. It is useful to record

    τ = um = ba/(1+cf) ≥ cf/(1+cf) = (c²+h)/J.

When τ > 1 we have f/a < w, so Λ ≤ 1 by (3).
Take

    ν = u/c,     M = 2ν,     Q = Jν.

Then MQ = 2λ < 1, and both common slopes are between
−ν and 0 since h/(cm) = (f−c)/(a√J) ≤ ν.
Also m > hQ/c since τ > λh. Both denominators in §5
are positive on their intervals. For W, after multiplying
the denominator by u² its value at Q/h₀ is at least

    τ²−λhτ+u²(1−λh) > 0.

The prescribed f_C has slope 1/(t√J) in I, below Q
since 1/t < bc. In these coordinates A,B are represented
by (1,0,c), (1,uJ,c). Their slopes are 0,Q at I and
−ν/h₀,(Q−ν)/h₀ at II.

### Projecting A,B to III

Their projected slopes q_A,q_B are positive, with

    q_A = m(1−h)/[c(1+m²)+h/c],
    q_B/Q = [u²(1+h²/c²)+τ(1−h)/J]/[τ²+u²(1+h/c²)−λτh].

Both are at most Q. Indeed q_A/Q ≤ 1/(τJ) < 1, and
for q_B use τ−λh ≥ (1−h)/J. The latter follows since
(c²+h)/J−λh−(1−h)/J is affine and positive at h = 0,1.

The product of III(q_A) and III(q_B) is positive, as
all components are positive. Their images under R are
at most Q/h₀. To check the lower bound write

    h₀ R(q) = (1−τ)q−νh.

For τ ≤ 1 the bound follows immediately. For τ > 1,
use b²(1+1/c²) = Λ ≤ 1. Then

    (τ−1)q_A/ν < 1,
    (τ−1)q_B/ν ≤ (τ−1)[1+τ(1−h)]/[τ(τ−λh)] < 2−h.

This proves R(q) ≥ −2ν as required.

### The two remaining projections

If τ < 1, W and R after P increase, and (4) gives the
required endpoint comparisons since m > hQ/c. Equality
τ = 1 is excluded by nonorthogonality of D,E.

Suppose τ > 1. Both maps now decrease. First

    W(−2ν) ≤ 2ν(τ−1)/(1+m²) < Q.

For the other end use the denominator estimate above
and b² < 1. Then

    −W(Q/h₀)/ν ≤ [b²(τ−1)+τh]/[τ(τ−λh)] < 2,

since 2τ−1 < 2τ(τ−1/2). For R after P use

    (τ−1)P(Q)/ν ≤ (τ−1)b²(1+h²/c²)/[τ(τ−λh)] < 1,
    (τ−1)|P(−2ν)|/ν ≤ 2u²(1+1/c²)+h = 2λ+h.

The first gives R(P(Q)) ≥ −2ν and the second gives
R(P(−2ν)) ≤ 2λν/h₀ < Q/h₀. This checks both remaining
maps in §5. The theorem follows.
