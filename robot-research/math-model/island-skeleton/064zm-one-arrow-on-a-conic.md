# A witness using a blocker with two witnesses on the same conic

Take real rays in dimension three with all perpendicularities
and a list of orthogonal triples. Suppose five independent
selections meet all listed bases except F. Three blockers
A,B,C are perpendicular to different axes of F and D,E block
none. This note studies the projected right angles

    ABD,    BDE,    CDE.

Here ABD means that B,D have perpendicular projections onto
A⊥. This is type 17 of [064q](064q-witness-types.md).
The name of the note refers to the arrow from A to B and
the two right angles BDE and CDE with common endpoints D,E.

**Partial theorem.** Suppose
the three blockers can be oriented with all mutual products
positive. If in these orientations the projections of A,C
onto B⊥ have negative product, or the projections of A,B
onto C⊥ have negative product, then the system is colourable.

This works for any number of bases. The other cases are
left open here. By the result on types 0–7 in
[064zk](064zk-the-third-witness-uses-both.md), one can
also rule out **zero** products of these projections.
For the proof below we can interchange B,C, keeping
track of which one is used at A.

## 1. Parameters

We may assume that the three blockers span by
[064zb](064zb-three-blockers-span.md). Use the chart of
[064za](064za-two-witnesses-using-the-interiors.md), now
without ABC. Choose B,C unit with B·C = p > 0, and put
k = √(1−p²). In orthonormal coordinates take

    B = (1,0,0),    C = (p,k,0),     Z = (0,0,1),
    Y = (0,1,0),    Y′ = (k,−p,0),   Y·Y′ = −p.

The axes of F blocked by B,C respectively have the forms

    f_B = Z−tY,      f_C = Z−TY′,    tT = 1/p,    t,T > 0.

Indeed neither axis can be Z since it has both B,C
as blockers. If f_B were Y, then f_C would be Z,
and the same argument applies after exchange. Choose the sign of Z
to make t positive. The remaining axis is

    f_A = (p(1+t²)/k, 1, t).

Represent A with last coordinate one. Thus

    A = Z−rY−k R B = Z−sY′−k S C,
    R = (t−r)/[p(1+t²)],    S = r+pR,    s = k²R−pr.

The first identity for R uses A·f_A = 0. We also have
S = (T−s)/[p(1+T²)], R = s+pS, and

    k² R = s+pr,     k² S = r+ps.

Exchange of B,C thus exchanges r,s and R,S.
Observe that

    R S > 0    iff    −1/t < r < t    iff    R,S > 0.

Indeed S = t(1+rt)/(1+t²). This is exactly the first
hypothesis of the theorem. With these signs use −A,B,C
as the positive orientation. In that orientation the two
projected products in the theorem are k r at B and k s at C.
Thus for the rest of **this theorem**, after exchange if
necessary, write

    s = −q < 0,    t > r > 0,   0 < q < pr,    R,S > 0.
    F₀ = pR = (t−r)/(1+t²) < 1/2,       rF₀ < 1/4.             (1)

The last bound follows from 4r(t−r) ≤ t².
The angle at A is now ABD or ACD.

### Two reciprocals and a line

Both D,E have nonzero Z coordinates. Indeed if one
is in the B,C plane then the other must project
along Z in both B⊥ and C⊥ by the right angles, so it
would be perpendicular to both. A zero ratio in the
next display would force the other ray into that plane.
By BDE,CDE we therefore have

    D = ((j+pi)/k,i,1),     E = ((−1/j−p/i)/k,−1/i,1),

where i,j are the ratios of the Y,Y′ components of D
to its Z component. D and E can be exchanged in this
display by replacing i,j by −1/i,−1/j.

The remaining angle says that D lies in a fixed plane
through the origin. In these coordinates the equation is

    j = −z−μ i,        z = μ r−q,

with the following coefficients.

| Angle | z | μ |
|:---|---:|---:|
| ABD | k² R/(1+r²) | (p+rq)/(1+r²) = p−rz |
| ACD | k² S/(p+rq) | (1+q²)/(p+rq) |

Indeed for ABD, (A·A)(B·D) = (A·B)(A·D)
simplifies to j+pi = z(ri−1). For ACD exchange B,C
and solve for j. Both rows give

    0 < z < μ r,      0 < μ < 1/p.

In the second row μ > p since

    μ−p = k²(1−qR)/(p+rq),       qR < rF₀ < 1/4.

In particular i,j cannot both be positive.

## 2. A test at B and D

Drop B,D, keeping A,C,E and prescribing f_B. Use
[064m §2](064m-five-for-one-miss.md). We recall the
comparison in 064za §1 with the parameter change at A.
Put

    d = j+pi,       G = 1+i²,       K = k² G+d².

Take common normal (0,1,−i) and transverse directions
(0,i,1), (−k G,di,d). We get the following ratios on
unit directions, with the second rescaled.

| Ray | α | √K β |
|:---|---:|---:|
| A | g = (ri−1)/(r+i) | u₀ = dg−k² R G/(r+i) |
| C | i | v₀ = ij−p |
| E | 0 | e₀ = −i/j−p |
| f_B | f = (ti−1)/(t+i) | df |

First-column products must exceed −1. Second-column
products, and products between the second column and d
times the first, must exceed −K. This convention works
for either sign of d by reversing the second transverse
when needed.

Here we apply the table only with i > −r. Then
g < f < i, and 1+gi = rG/(r+i) > 0. For the other
comparisons it suffices to check products within

    u₀, v₀, e₀, dg, di, 0.

Use

    dg > u₀,       di > v₀,      v₀−u₀ = G(j+s)/(r+i).

### Positive i and negative j

Write j = −J, with J > 0. If J < pi in the original
chart, then μ < p, so we are in the ABD row and i > 1/r
by d = z(ri−1). Exchange D,E. The new i is in (−r,0)
and the new j is positive with d > 0, and e₀ is the
original J/i−p < 0. The whole table is nonpositive.

Equality J = pi is excluded by B·D ≠ 0.
If J > pi, the least of the six entries is v₀ since
s < 0, e₀ > v₀, and d < 0 gives dg > di. We need
only check the two products

    K+v₀e₀ = d(1+j²)/j > 0,
    K+v₀dg = G[k²+d(rj+p)/(r+i)].

Consequently failure requires

    pJ−i ≥ r[k²+J(J−pi)],      J < p/r.                         (2)

The second inequality follows from the sign of rj+p.
This last test also applies after exchanging D,E.

### Positive i and positive j

In this case d > 0. The maximum is di, and by j > 0,
v₀ can be disregarded as a minimum if v₀ ≥ 0. When
v₀ < 0 we have e₀ < v₀. Thus the remaining products are

    K+di u₀ = G[k²+d(rj−si)/(r+i)] > 0,
    K+di e₀ = k²+j²+pij−pi³/j−p²i².

For the first use s < 0. The second is positive whenever

    (j/i)³ ≥ p.

Indeed if j/i ≥ 1 it follows by comparison term by term.
Otherwise write the nonconstant part as
j²[1+pi/j−p(i/j)³(1+p j/i)].

## 3. Finishing the proof

When i > 0 we have j < 0 by the line equation.
When j > 0 write i = −u. Then j < u/p, so after
exchanging D,E, the positive first ratio 1/u and
the negative second ratio −1/j fall under the case
J > pi of §2. Both cases are finished by hand in
[064zm1](064zm1-two-opposite-ratios.md), using three
sectors when (2) holds.

This leaves i,j < 0. See
[064zm2](064zm2-two-negative-ratios.md) for the proof.
It uses the last comparison of §2 after exchanging
D,E. The hand proof uses
[064zzi](064zzi-a-discriminant-for-one-arrow.md) in place of
the final bounded rational check.
