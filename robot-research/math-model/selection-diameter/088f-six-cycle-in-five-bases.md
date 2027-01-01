# A six-cycle in the five-basis cap problem

**Lemma, computer-assisted.** Pattern 13 of
[027g](../zero-arcs/027g-five-contexts.md) cannot have a low
completion at every pair. More explicitly, take a real unit
pole h in dimension three. Put

    F = 1/√5,    D = 1−2F,    γ = √(D/F),    τ = (√5−1)/2.
    H(X) = (h·X)/√F.

Call a ray low if its squared height (h·X)² is **strictly below**
D. Use unit representatives and take their signs so H is
nonnegative, except where specified. A pair means perpendicular
rays with a low common normal.

In the notation of 027g, the five pairs are 01, 23, 45, 67, 89
and there are additional perpendicularities

    02, 04, 16, 18, 27, 39, 58.

The six-cycle is 0,2,3,9,8,1. Write these six rays as

    A,C,E,L,V,B

respectively. Thus A,B are a pair, C,E and V,L are pairs, E ⊥ L,
C ⊥ A and V ⊥ B. The other two pairs link B to C and A to V,
meaning that the two indicated rays are perpendicular to different
ends of the linking pair. All ten rays are distinct.

## 1. Two inequalities for a link

If X,Y are linked and j = X·Y ≥ 0 then

    H(X)+H(Y) ≤ g(j) = 2+τ−j−(j−τ)².                           (1)

For j ≥ 0.39 we will also use the sharper upper bound

    β(j) = 2γ√j + 2√(1−j).

Indeed [088g §1](088g-four-linked-pairs.md) proves the bound β
for j ≥ 0.39. Its proof works unchanged for j ≥ 1/10 since
4j > D(2+2j) already there. In the open interval (0,1),

    −2β″(j) = γ j^(−3/2) + (1−j)^(−3/2)
             ≥ (1+γ^(2/5))^(5/2) > 4,

by minimising the middle expression. Since β(τ) = 2 and
β′(τ) = −1 this gives (1) down to 1/10. On [0,1/10], g is
at least √5, so the global bound 2.224 from 088g suffices.

## 2. Normalised heights

Use A,B,N as the coordinate axes and set

    x = H(A), y = H(B), z = H(N), w = γ²−z² > 0,
    u = H(C), v = H(V), p = 1−u², q = 1−v².

Thus x²+y² = 2+w. By symmetry we can take x ≤ y.

**Both p and q exceed w.** For C use
[088b (3)](088b-sharp-three-bases.md#1-two-perpendicular-choices-with-a-common-blocker)
on the perpendicular choices 1,6. Their other pair members 0,7
are perpendicular to C, so the two remaining slots are N and a
low ray. We obtain

    1−F u² + F z² + D > 3−√5.

This is exactly p > w. For V use the perpendicular choices 0,4
and the blocked slots 1,5.

We have H(E)² > 1+p and H(L)² > 1+q. Since E ⊥ L,
p+q < γ². In particular u,v > √(1−γ²) > 0.874.
Define l = y²−1 > 0 and use the coordinates

    C = (0,c,a),      V = (d,0,b),
    t = ay−cz,        r = bx−dz.

Then

    t² = γ²+l+p−w,          r² = γ²−l+q,
    c = (uy−tz)/(y²+z²),   a = (uz+ty)/(y²+z²),
    d = (vx−rz)/(x²+z²),   b = (vz+rx)/(x²+z²).                 (2)

In particular l ≤ γ²+q < 2γ²−p. Both c,d are positive since
u,v exceed z. The two links give y+u ≤ g(c), x+v ≤ g(d).

## 3. Signs of the two projections

First t > 0. Otherwise t < −γ by (2), so a < 0 and c ≥ u/y.
This gives y+u+c ≥ 1+2u > 2+τ, contrary to (1).

We also have r > 0. Suppose r ≤ 0. If b ≤ 0 then d ≥ v/x,
giving x+v+d ≥ 2√v+v > 2+τ, again impossible. Otherwise
bx ≤ dz, so

    d ≥ x/√(x²+z²).

The following short table separates the possibilities. In a row
assume l in [J,K]. When p ≤ P, use the lower bounds

    Y = √(1+J),   U = √(1−P),
    c₀ = (UY−γ√(γ²+K+P))/(1+K+γ²)

for y,u,c. When p ≥ P use the lower bounds

    X = √(1−K),   Z = √(1−γ²+P),   d₀ = X/√(1−K+γ²)

for x,v,d, using p+q < γ². All used arguments of β(j) exceed
0.39, where it is decreasing. The last columns give strict lower
bounds in thousandths.

| J | K | P | Y+U−β(c₀) | X+Z−β(d₀) |
|---:|---:|---:|---:|---:|
| 0 | .37 | 0 | | 3 |
| .37 | .40 | .06 | 2 | 5 |
| .40 | .41 | .07214 | 6 | |
| .41 | .44 | .06214 | 12 | |
| .44 | .473 | .03214 | 46 | |

In the last three rows p < 2γ²−J < P. Thus a link always fails.
This proves r > 0, hence all of a,b,c,d are positive.

## 4. Opposite rotations of the two remaining rays

The vectors (0,a,−c) and (b,0,−d) have normalised heights t,r
in (0,1), by (2) and l < 2γ²−p. Since H(E), H(L) exceed
one, the coefficients of A in E and of B in L must be positive.
Moreover H(E) > √(1+p) > x. Hence E rotates from A towards
(0,a,−c), and perpendicularity forces L to rotate from B **away**
from (b,0,−d). In slope coordinates, up to positive factors,

    E ∝ (1,a m,−c m),       L ∝ (−b n,1,d n),
    m > 0,                   n = a m/(b+cd m) > 0.

Write E₀ = √(1+p), L₀ = √(1+q). We have

    x+t m > E₀ √(1+m²),      y−r n > L₀ √(1+n²).

In particular f = y²−L₀² = l−q > 0. Put e = E₀²−x² = l+p−w.
Squaring and taking the nearer roots gives

    m > e/(xt+γ E₀),          n < f/(yr+γ L₀),

using x²+t²−E₀² = y²+r²−L₀² = γ². Since n increases in m,
a necessary condition is

    W = a e(yr+γ L₀) − b f(xt+γ E₀) − cd e f < 0.               (3)

## 5. A four-variable inequality

Set P = p−w, Q = q−w, s = 1−r/γ. The remaining domain lies in

    0 ≤ s ≤ 1,      P,Q,w ≥ 0,      P+Q+2w ≤ γ².

All quantities are explicit functions there. Take

    f = γ² s(2−s),   e = f+P+Q+w,      r = γ(1−s),  t = √(γ²+e),
    x² = 1−f−Q,      y² = 1+f+Q+w,      z² = γ²−w,
    u² = 1−P−w,      v² = 1−Q−w,        p = P+w,     q = Q+w,

with nonnegative heights. Use (2) and (3) and put

    G = g(c)−y−u,    H₀ = g(d)−x−v.

The last step is the following inequality on the entire displayed
domain, proved by rational intervals.

    J = W − (11/20)(G+H₀) − QG/2 ≥ 0.                           (4)

As G and H₀ are nonnegative by (1), this contradicts (3).

Run [five_hexagon.py](five_hexagon.py) with assertions enabled.

~~~bash
python3 -B five_hexagon.py
~~~

The verifier uses integers in units of 2⁻⁴² with outward rounding.
It checks the table in §3 too. To check (4), evaluate the first
partial derivatives by interval differentiation on a box. A
lower bound is the value at its dyadic centre plus the lower ends
of the products of the derivative intervals and the coordinate
displacements from that centre. This is the mean value theorem
along a segment. A nonnegative derivative permits restriction to
the lower face. A nonpositive derivative in s permits restriction
to the upper face. These restrictions preserve the domain condition.
Otherwise bisect, sharing the boundary.

There is one exact zero to handle. On P = Q = w = 0 we have
J(0) = 0 since c = d = τ there. On this line J is even as a
function of f near zero. Reversing f swaps x and y, t and r,
a and b, c and d. Also e = f and E₀ = L₀ = 1. Thus the first
derivative in s at zero vanishes. The verifier checks a positive
second derivative in s on the four consecutive intervals of
width 1/256 from zero through 1/64.

The check makes 7,436 splits and 1,502 reductions to faces.
Of 7,437 leaves, 6,805 close by the mean value bound, 631 are
outside the domain and one uses the line argument. This proves
(4) including the limiting configuration.
