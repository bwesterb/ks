# A witness using a blocker forces positive signs in type 17

**Hand theorem.** In type 17 of [064q](064q-witness-types.md),
an uncolourable system requires

    (A·B)(B·C)(C·A) > 0.

As usual it suffices to assume the angle equations

    ABD,    BDE,    CDE.

No bound on the number of rays or bases is needed. By
[064zm](064zm-one-arrow-on-a-conic.md), the remaining
case must also have **r,s > 0** in its notation.

## 1. Signs and parameters

Use the coordinates of 064zm §1. We can assume the
blockers span by [064zb](064zb-three-blockers-span.md).
For a negative triple product we have RS < 0. Exchange
B,C if necessary so that R < 0. Write

    ρ = −R,      q = −s,     T = 1/(pt).

Then

    A = Z−rY+kρ B = Z+qY′−kS C,
    ρ = (r−t)/[p(1+t²)],     S = t(1+rt)/(1+t²),
    r = S+pρ > S > t > 0,    q = pS+ρ > pr > pt = 1/T,
    k²ρ = q−pr,              k²S = r−pq.

Write i,j for the ratios of D as in 064zm, so

    D = ((j+pi)/k,i,1),     E = ((−1/j−p/i)/k,−1/i,1).

The angle at A is ABD or ACD. As in 064zm, the two
possible equations are

    ABD      j = z−(p+rz)i,     z = k²ρ/(1+r²),
    ACD      i = −Z₀−(p+qZ₀)j,  Z₀ = k²S/(1+q²).                (1)

## 2. Like signs

Here we give one construction dropping B,C,E and
prescribing A,D,f_B.

First suppose i,j > 0. Only ABD is possible, and
j+pi = z(1−ri) gives ri < 1.

If i,j < 0, only ACD is possible and q(−j) < 1.
For this case exchange B,C and reverse Z. Use the
negatives of the old representatives of A,D,E.
The new i,j are the old −j,−i. Also r,q are
exchanged, and so are ρ,S. Thus the same formulas
for A and D,E and the relations

    r = S+pρ,      q = pS+ρ,       ρ,S > 0,      ri < 1

hold in the new coordinates. We will not need the
formulas in t. The prescribed axis f_B in the
original naming lies between the common normal Z
and the projected A in its plane since 0 < t < r
in that naming. So in both cases its inclusion is
automatic.

### Intervals

Put

    B(x) = Z+xY,     C(y) = Z−yY′,     d = j+pi,     h = i+pj.

Thus

    D = B(i)+(d/k)B = C(−j)+(h/k)C,
    E = B(−1/i)−[h/(kij)]B = C(1/j)−[d/(kij)]C.

We have pj < r. Indeed by (1), j ≤ k²ρ/(1+r²) in
the first case, and in the exchanged case
j ≤ k²ρ/(1+r²) as well. Hence pij < 1.
Also p q < r.

Take M slightly below 1/i and use

    B   [−M,i],     C   [−N,pi],      N = max(q,(d M+k²ij)/h).

These intervals contain the projections of A,D and
the common normals at 0,0 for BC and at B(i),C(−j)
for BE and CE. Indeed at M = pj the expression
(d M+k²ij)/h equals j, and we take M > max(r,pj).
Projection between B⊥ and C⊥ multiplies slopes by p,
and pM < N < M/p by direct substitution. Thus the
two widths are below 90° and their projections are inside.

Use the E interval as at the start of
[064zm1](064zm1-two-opposite-ratios.md). For rays in
E⊥ the slopes x,y after projection to B⊥,C⊥ satisfy

    d x − h y = k²ij.

Thus x in [−M,i] ensures both projections lie in the
required intervals. All source projections to E⊥
have positive Z component. For sources in B⊥ and C⊥
this follows by

    1+M/i < E·E,      1+pi/j < E·E,

using pij < 1. From B, immediate return now suffices.
From C, the resulting x increases with y, by immediate
return to C and the increasing relation above. The
upper endpoint at pi gives x ≤ i since immediate return
moves y toward −j. If N = (d M+k²ij)/h the lower
endpoint is likewise covered. If N = q, then the
projection of C(−q) into E⊥ has x > −1/i, by testing
against B(i) in E⊥ and using piq < 1. This gives
x > −M for M sufficiently close to 1/i.

### The two remaining projections

Put

    W = E·E,      L_A = A·E = 1+r/i−ρ h/(ij),
    L_D = D·E = −hd/(k²ij).

Both L_A,L_D are below W by ri < 1. The projections
to E⊥ therefore have positive Z component. They have
x > −1/i by testing against B(i), so x > −M after
the same choice of M. For D the projected x is at most
i since L_D < 0. For A its projected x is at most the
one obtained from B(−r). Indeed the formula

    (−r+L_A/(iW))/(1−L_A/W)

increases with L_A, and B(−r)·E > L_A. Finally the
two projections have positive product by

    W(A·D)−L_A L_D
       = (1−ri)W + (1+r/i)hd/(k²ij) + ρ d(1+1/i²) > 0.

Applying [064s](064s-widening-all-sectors.md) as in
064zm1 finishes this construction.

## 3. Opposite signs

Exchange D,E if necessary so that i > 0 and j = −J < 0.
The angle at A may now use E. Write

    m = (i−pJ)/k²,     n = (J−pi)/k²,    i = m+pn,    J = n+pm.

Both m,n are nonzero since D is nonorthogonal to B,C.
At least one is positive.

Four consequences of (1) will be useful.

| Angle | Identity | Positive parameter |
|:---|---|:---:|
| ABD | n = ρ(ri−1)/(1+r²) | m |
| ACD | m = S(qJ−1)/(1+q²) | n |
| ABE | m = ρ J(i+r)/(1+r²) | m |
| ACE | n = S i(J+q)/(1+q²) | n |

For example the third and fourth rows follow by inserting
−1/i,1/J in place of i,j in (1). For strict positivity
in the first two rows use r > pρ and q > pS.

### Comparisons at B,D

Use the table of 064zm §2 with s = −q and R = −ρ.
Write the second column entries for A,C,E as u,v,e
and the two extreme first-column candidates as g,f.

    d = −k² n,      K = k²(1+i²)+d² = k²(1+m²+n²+2pmn),
    g = (ri−1)/(r+i),      f = (ti−1)/(t+i),
    v = −iJ−p,             e = i/J−p,
    u = dg+k²ρ(1+i²)/(r+i) = v+(1+i²)(J+q)/(r+i).

The first column passes since f < g < i and 1+fi > 0.
Products involving at least one of u,v,e, with the
other entry from

    u, v, e, dg, di, df, 0

must exceed −K.

If n > 0 the minimum is v since d < 0, e > v and
di > v. It suffices to check K+ve, K+vu, K+vdf.
The first is positive by 064zm §2. For the other two,
multiplying by (r+i)/[k²(1+i²)] and (t+i)/[k²(1+i²)]
respectively gives

    F_B = S(1+J²)+m(1−qJ),     m+t(1+nJ).                        (2)

### Comparisons at C,D

Assume J < T. Use the same chart exchanging B,C.
For clarity we display the entries with subscripts.

    d_C = k² m,           K_C = K,
    g_C = (1−qJ)/(q+J),   f_C′ = −(1+TJ)/(T−J),
    v_C = v,              e_C = J/i−p,
    u_C = d_C g_C+k²S(1+J²)/(q+J)
        = v+(1+J²)(r+i)/(q+J).

The first column passes since f_C′ < −J < g_C and
1+f_C′ g_C > 0 by qT > 1.

When m > 0 and i ≤ 1/t the minimum is v, since

    d_C f_C′−v = (1+J²)(1/t−i)/(T−J) ≥ 0.

Also d_C g_C < u_C and K+v e_C = d_C(1+i²)/i > 0.
Thus we need only check K+v u_C. Multiplying it by
(q+J)/[k²(1+J²)] gives

    F_C = ρ(1+i²)+n(1−ri).                                       (3)

## 4. Outside m,n > 0

### Negative m

Here n > 0. For ACD use (2). The first expression
equals S(J+q)²/(1+q²), strictly positive. For the
second use m ≥ −S/(1+q²) and

    S/t = 1+ptρ < 1+q²

since q > pt and q > ρ.

For ACE use the fourth row of the table in §3, giving

    m = i(1+qρ−pS J)/(1+q²).

Thus J > (1+qρ)/(pS) > T since q > pt and S/t = 1+ptρ.
Both comparisons (2) are positive. Indeed qJ > 1, and
m > −pn while tJ > 1/p.

### When i ≤ 1/t

Suppose m > 0 and i ≤ 1/t. Then J < i/p ≤ T so
we can use (3). When n ≥ 0 this expression is positive,
immediately if ri ≤ 1. Otherwise use n < i/p and

    pρ(1+i²)−i(ri−1) = (1−ti)(irt+i+r−t)/(1+t²) ≥ 0.

For n < 0 we are done when ri ≥ 1. The ABE row
cannot have ri ≤ 1 with n < 0, since

    n = J[1−pρ(i+r)/(1+r²)],       pρ < r.

Thus only ABD remains, when (3) equals
ρ(i+r)²/(1+r²) > 0.

### Negative n and i > 1/t

Only ABE is possible. Its formula for n above gives

    i > (1+rS)/(pρ),        J > (1+rS)/ρ.

For the second use J = i(1+r²)/[p+rq+k²ρ i],
increasing with i, at equality in the first. In
particular qJ > 1. Also

    F_B = S(1+nJ)+m(1−ρ J) < S−irS < 0

using m > i.

When J < T use C,D. All first-column entries are
nonpositive including g_C, and all second-column entries
are nonpositive since

    u_C = k² F_B/(q+J),     e_C = k² n/i.

When J > T use B,E. Insert i′ = −1/i, J′ = −1/J
in the B,D table. Equality J = T would make E
perpendicular to f_C, impossible. In the new table we
have −t < i′ < 0, f′ < g′ < i′, d′ = k²m/(iJ) > 0.
The first column passes since 1+f′g′ > 0. Also

    v′ < u′,   v′ < e′,   d′f′ ≥ v′,   u′ > d′g′

using q > 1/J and pt > 1/J. Here e′ = J/i−p < 0,
and all three scaled first-column entries are negative.
We need only check K′+v′u′. Its sign is that of the
new expression (2),

    S(1+1/J²)−n(1+q/J)/(iJ) > 0.

This finishes the cases outside the positive quadrant.

## 5. The remaining comparisons for m,n > 0

We can now suppose i > 1/t. By (2) we can suppose

    F_B ≤ 0,         qJ > 1.

Introduce

    a = k²m,     b = k²n,      X = (qJ−1)/(q+J),
    Z₁ = k²S(1+J²)/(q+J) ≤ aX.

### C,D

If J < T the table of §3 now has

    u_C = Z₁−a X ≤ 0,    d_C f_C′ = −a Y,
    e_C = b/i,            Y = (1+TJ)/(T−J).

The only positive entry is e_C. All others are bounded
below by v or −aY, and K+v e_C > 0. Thus it suffices to have

    J < T,        Y < U = K i/(ab).                              (4)

### C,E

Use the C,D chart with i′ = −1/i, J′ = −1/J.
Now

    d′ = −b/(iJ),           K′ = k²(1+1/J²)+d′²,
    g′ = 1/X,               f′ = (T−J)/(JT+1),
    v′ = −p−1/(iJ),         e′ = a/J,
    u′ = (Z₁−b/i)/(J X).

Again the first column passes since f′ < 1/J < g′
and 1+f′g′ > 0. We have v′ < u′ by ri > 1, while
u′ < e′ by Z₁ ≤ aX. The minimum of the entries is v′
or d′g′. The maximum is e′ or d′f′. Products between
two scaled first-column entries already pass since
1+f′g′ > 0 and K′ > d′².

The product v′e′ passes by the formula for K+ve
of §3 with exchanged indices. For v′d′f′,
the quantity K′+v′d′f′ has the sign of

    k²+d′(p−T/i)/(T+1/J) > 0

by the second identity of 064zm §2 for opposite signs.
For the strict sign use |d′| < k²/i and pJ < i.
Thus it suffices to have

    X > V = ab/(K′ i J²),                                        (5)

which checks e′d′g′.

## 6. The two thresholds overlap

The following three inequalities depend only on p,m,n.

    U > J,    J > V,    p m V/(J−V) < (U−J)/(1+JU).             (6)

We verify them just below. If (5) fails, then

    t < S ≤ m(qJ−1)/(1+J²) = m X/(J−X) ≤ m V/(J−V).

It follows that 1/T = pt < (U−J)/(1+JU), which is
exactly (4). This finishes the proof given (6).

### Polynomial arithmetic

Write

    H = m²+n²+2pmn,      L = k²mn,
    M = H i−L J,          N = H J−L i.

Then

    U = (1+H)i/L,       V = L i/(H+i²J²).

Both M,N are positive. Indeed

    M = m³ + p(p²+2)m²n + 3p²mn² + pn³

and N exchanges m,n. This proves the first two bounds
of (6). The third, on clearing positive denominators,
asks for

    (i+M)(N+i²J³) − p m L i [L+(1+H)iJ] > 0.

Write this as i N plus the two homogeneous parts

    F = M N + i³J³ − p m L i(L+iJ),
    i² J G,      G = M J² − p m L H.

For ease of checking by hand, the coefficients in
descending powers of m are given here. In the row
labelled h the monomial is mʰ n^(6−h) in F and
mʰ n^(5−h) in G.

| h | F | G |
|---:|:---|:---|
| 6 | p(p²+1) | |
| 5 | p²(5p²+7) | p² |
| 4 | p(7p⁴+20p²+3) | p(p⁴+3p²+1) |
| 3 | 2p⁶+25p⁴+11p²+2 | 7p⁴+2p²+1 |
| 2 | p(7p⁴+18p²+5) | p(9p²+1) |
| 1 | 4p²(p²+2) | 5p² |
| 0 | p(p²+1) | p |

All are positive, proving (6) and the theorem.
