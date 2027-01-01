# Two witnesses using the same two interiors

**Hand theorem.** In [064q](064q-witness-types.md),
type 7 is impossible. In the real three-dimensional
setting, suppose five independent rays meet all listed
bases except F. The blockers A,B,C hit different axes
by perpendicularity, and the interiors D,E are
nonorthogonal to all axes. Suppose

    ABC,     BDE,     CDE

in the projected right-angle notation. Then the system
is colourable, with all perpendicularities respected.

We will use two stars except in a case where three
compatible intervals work. No size bound is needed.

## 1. Coordinates and a test at B

Use [064x §1](064x-two-reciprocal-blockers.md). In particular

    B = (1,0,0),    C = (p,k,0),    A = (a,r,−1),
    p = rs ≤ 1/3,   k² = 1−p²,      a = sH/k,   H = 1+r².

All these parameters are positive and

    k² ≥ 2p√(H(1+s²)),     4p²s² < 1−6p².                      (1)

The last inequality follows by squaring the first.
Write Z = (0,0,1), Y = (0,1,0), Y′ = (k,−p,0).
The axes blocked by B,C are respectively

    Z−tY,      Z−TY′,     t > r,    T > s,     tT = 1/p.

Use the ratios of the Y,Y′ components of D to its
Z component, denoted i,j. They are finite and nonzero.
Indeed, if D were in the B,C plane, E would project
along Z in both B and C by the right angles, so E
would be perpendicular to both. The same holds with
D,E exchanged, and a zero ratio for either would force
the other into that plane. Thus

    D = ((j+pi)/k,i,1),       E = ((−1/j−p/i)/k,−1/i,1).

Exchanging B,C swaps i,j and r,s. Exchanging D,E
replaces i,j by −1/i,−1/j.

Drop B,D, prescribing A,C,E and Z−tY. Put

    G = 1+i²,   d = j+pi,   K = k²G+d² = k²+i²+j²+2pij.

Assume i > −r. Use common normal (0,1,−i) and transverse
directions (0,i,1) and (−kG,di,d). For the ratios α,β
of transverse to common components on unit directions
we obtain the following table.

| Ray | α | √K β |
|:---|---:|---:|
| A | g = (ri−1)/(r+i) | u = dg−sHG/(r+i) |
| C | i | v = ij−p |
| E | 0 | e = −i/j−p |
| Z−tY | f = (ti−1)/(t+i) | df |

By [064m §2](064m-five-for-one-miss.md) we can fill
both stars if products within the first column exceed −1,
and products within the rescaled second or between it and
d times the first exceed −K. Indeed the transverse units
have inner product d/√K, of either sign. The first test
holds since g < f < i and gi > −1.

It suffices for the other tests that all products within

    u, v, e, dg, di, 0

exceed −K. We will use

    dg ≥ u,     di ≥ v,     v−u = G(j+s)/(r+i).                  (2)

## 2. Opposite signs

Exchange D,E if needed to take i > 0 and j = −J < 0.
Equality J = pi is impossible since D is nonorthogonal
to B.

If J < pi, exchange B,C when J < s. This gives
−r < i < 0 and d > 0 in the new notation since
the new d is the old i−pJ. When J ≥ s instead we
have i > 1/r. Exchange D,E to get the same new
inequalities. In both cases now i < 0, j > 0 and
e < 0 since in the first exchange e = J/i−p in
the original letters, and likewise in the second.
The whole table is nonpositive.

If J > pi, take J ≥ s. This can always be done by
exchanging both pairs when J < s, since then
i < 1/r. The new parameters are i′ = 1/J, J′ = 1/i
and s′ = r. Now d < 0 and by (2) the minimum is v.
Indeed e > v by subtraction and dg ≥ di. Only the
products of v with e and dg need checking. They pass
by the identities

    K+ve = (1+J²)(1−pi/J),
    K+v dg = G[k²(i+r)+r(J−s)(J−pi)]/(i+r).

## 3. Like signs and the three tests

By the two exchanges take 0 < i ≤ j. Put

    q = i/j,     w = 1/i,    h = 1/j = qw,
    W = 1+pq,    U = q+p.

Here d > 0. By (2) the maximum is di and the minimum
is u or e. Directly

    K+di e = k²+j²+pij−pi³/j−p²i² > 0,
    K+di u = G[k²(r+i)+(rj−si)(j+pi)]/(r+i).

Thus unless B,D works we have si > rj and

    k²(h/s)(1+rw) ≤ W(1−r/(sq)).                                 (3)

Exchanging B,C gives the C,D test. Its second product
above passes since si > rj, so we can assume

    k²h² ≤ p/q+p²−q²−pq.                                        (4)

In particular q < 13/20, since the right side decreases
with q, increases with p, and is negative at q = 13/20,
p = 1/3. Also h < s. Otherwise the left side in (3)
would be at least k²(1+p/q) > W by q²+pq+p² < 1.

Test C,E by both exchanges, so the new i,j are −h,−w.
Set

    D₀ = w+ph = wW,     K₀ = k²(1+h²)+D₀².

Now the maximum of the six entries after the table is
D₀(1+sh)/(s−h) and the minimum is −U. For the minimum,
the new v is hw−p, and the new u exceeds −U because

    (s−h)(u+U) = qs−r+h(1/q−q)+h²(s/q−r) > 0.

Thus assume

    K₀(s−h) ≤ D₀ U(1+sh).                                        (5)

## 4. Consequences of failing all three tests

We prove from (3)–(5) that

    w ≥ r,          pws < 1.                                    (6)

### The lower bound on w

Suppose w < r. Put z = w/s. Then (3) gives
k²qz < W(1−z/q), whence

    z < qW/(W+k²q²) < 1/2.

The last expression before 1/2 increases with p,q
and can be checked at p = 1/3, q = 13/20.
We have sw < p and s² > p/q. Therefore the right
side of (5) divided by the left is at most

    z(q+p) / [(1−qz)(k²/W²+pz²/q)].

This is less than one. Indeed replace q by 13/20 and
k²/W² by its lower bound 3200/5329. The resulting bound
increases in z and p since the constant 3200/5329 exceeds
both pz²/(13/20) and z². At z = 1/2, p = 1/3 its value
is 4087343/4089015. This contradicts (5).

### The upper bound on pws

Suppose pws ≥ 1 and put

    λ = p/q,     v₀ = q²,     μ = h/s,     δ = r/(sq).

Here μ < 1. Since K₀ ≥ D₀² and 1/(ws) ≤ p, (5) gives

    W(1−μ) ≤ U² = (1+λ)²v₀.

By (1) we have δ > 4λ³v₀/(1−6p²). Use (3) with
rw = λμ and W−k² = λ(1+λ)v₀. We obtain

    W(1−μ) ≥ Wδ+k²λμ²−λ(1+λ)v₀μ.

Insert k²μ² ≥ 1−p²−2U² and p² = λ²v₀, and combine
the two bounds on W(1−μ). This gives

    λ/v₀ + 4λ³/(1−6p²) < 1+5λ+6λ²+3λ³.                        (7)

But (4), w ≥ 1/(ps) and (1) imply

    λ/v₀ ≥ 1+λ−λ²+k²w² > 1+λ−λ²+4k²/(1−6p²).

Use this bound on two thirds of λ/v₀ and write the
remaining third as 2λ³/(6p²). The left side of (7)
is then larger than

    (2/3)(5/3+λ−λ²) + (20/9+4λ³)/(1−6p²) + 2λ³/(6p²).

By Cauchy the last two terms sum to at least
(√(20/9+4λ³)+√(2λ³))². Subtract the right side
of (7) and multiply by three. We get a lower bound

    7−13λ−20λ²+9λ³ + 2√(40λ³+72λ⁶)
    ≥ 7−13λ−20λ²+19λ³+10λ^(3/2)
    > 4−λ/2−20λ²+19λ³
    > (19λ+50/7)(λ−5/7)² ≥ 0.

The first line comparison uses 25/40+25/72 < 1 and
Cauchy. The next uses the tangent to 10λ^(3/2) at
λ = 25/36. This contradicts (7), finishing (6).

## 5. Three intervals after the tests fail

Drop B,C,D, prescribing A,E and one axis. In B,C use rays

    B(x) = Z−xY,       C(y) = Z−yY′.

If t ≤ w prescribe B(t) and set S = s. If t > w
prescribe C(T) and set S = T. In either case

    S ≥ s > h,        pwS < 1

by (6) and ptT = 1. In D use the rays

    D(x) = B(x)+k(ix−1)B/d.

Projection of D(x) to B gives B(x). We have
D(w) = B(w) and D(−ph) = C(h), the BD and CD
common normals. For the other endpoint of our interval
in D project C(S) to D. This is a positive multiple of
D(X), where, writing N = D·D,

    X = −pS+(1−jS)(i−pS)/(N−1+jS) ≤ −pS.

Here i > pS by pwS < 1. Also

    1+wX > 0,       −pX ≤ S.                                    (8)

Indeed the first inequality says the projected endpoint
has positive product with B(w), which follows directly
from C(S)·B(w) = 1−pwS > 0. For the second use

    −pX ≤ [p²+pij/(N−1)]S < S

since N−1 = i²+d²/k² ≥ 2ij.

Use the intervals

| Plane | Slopes |
|:---|:---|
| B | [X,w] |
| C | [−pw,S] |
| D | [X,w] |

Widths are below 90° by (8) and pwS < 1. They contain
the common normals at 0,0 for BC and at the indicated
slopes for BD and CD. For BC, projections multiply slopes
by −p, with containment by X ≤ −pS and (8).
Projection from D to B keeps the slope. Projection
from B to D sends the endpoint X toward the BD common
normal, since it is an immediate return to D from the
projection of D(X). This uses the contraction in
[064s §3](064s-widening-all-sectors.md).

For D to C, D(w) projects to C(−pw), and the other
endpoint projects between C(S) and C(h) by the same
contraction. Returning from C to D now also lands inside
at both endpoints. This checks all mutual projections
since projections are monotone in the charts about the
respective common normals.

### Prescribed projections

The axis is already in one interval. In B,C the remaining
prescriptions −A,E have slopes r,s and w,h respectively.
For projection to D note that each of −A,E can be written
both ways as

    B(x)−a₁B = C(y)−a₂C,        a₁,a₂ > 0,

where x is r or w and y is s or h. Its projection to D
has positive third component, since subtracting the positive
multiple of B or C can only raise this component from
the positive values for B(x) or C(y).

Write its projected slopes in B,C after this step as
x′,y′. Then x′ is at most the corresponding slope from
projecting B(x) to D. Indeed that slope is

    (x+iL/N)/(1−L/N),     L = B(x)·D,

and subtracting a₁B decreases L. The fraction increases
with L since x+i > 0. So x′ ≤ w. Likewise y′ is at
most the corresponding slope from projecting C(y) to D,
hence at most that from projecting C(S). For this last
comparison the two projections C to D to C move the
slope toward h and preserve order. But in D we have

    y′ = k²/d − (i+pj)x′/d,

a decreasing function of x′. This gives x′ ≥ X.
The prescribed projections therefore belong to the
intervals. Applying [064s](064s-widening-all-sectors.md)
finishes the proof.
