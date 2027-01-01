# Two acute projected angles exclude the cycle

**Hand theorem.** Suppose five independent rays meet all
but one required basis F in an uncolourable family of
distinct real rays in dimension three. Consider the three
projected right angles of type 12 in
[064q](064q-witness-types.md),

    ABD,       BCD,       CAE.

Here π_A denotes projection onto A⊥ and ABD means π_A B
is perpendicular to π_A D. The blockers are A,B,C. Orient
them with all mutual products positive if possible. In that
orientation **at least one of the projected angles at A and
B must be obtuse**. There is no bound on the number of rays
or bases in this result.

## 1. Parameters

Assume both projected angles are acute. Equality at a
right angle is already excluded in 064q. Use the same
coordinates as in [064zt](064zt-no-intersecting-witnesses.md),
derived from the blocker conditions and ABD. In particular
the sign of the projected product at B gives v > 0 below.

    A = (1,0,0),    B = (1,b,0),    C = (bT,u,1),
    f_A = (0,a,1),  f_B = (b,−1,a), f_C = (1+a²,b,−ab),
    R = b²,         P = 1/(1+R),    K = R P,
    T = (a−u)/(1+a²),    g = u+T,    v = R T−u.

Here b,u,T,v > 0, a > u and 4Tg ≤ 1. By ABD the second
coordinate of D vanishes. By BCD, C·D = P(B·C)(B·D).
By CAE, E lies in the span of C and its common normal
with A. Thus

    D = (1,0,−be),       e = P v = T−P g,
    E = l C + (0,−1,u).

The scalar l is nonzero and finite since E is nonorthogonal
to A and distinct from C. We have 0 < e < T. Also put

    V = 1+R e²,      Q = (1+R e T)/u,
    Z = 1+u²+R T²,   Δ = 1−u v.

The expression Δ/Z is A·π_C B, nonzero by 064q.
The proof separates negative and positive l.

## 2. Negative l

Try dropping A,D while keeping B,C,E and f_A. In the
two-star test of [064m](064m-five-for-one-miss.md) the raw
columns with factors 1 and 1/√V are

            A           D
    B       0           e
    C       1/u         Q
    E      −r          −r′
    f_A     1/a         1/a,

    r = (l+u)/(1−u l),        r′ = (u Q l+u)/(1−u l).

As in 064zt, products must exceed −1 within A and −V
otherwise. Here r′ < r < u and Q > max(e,1/u) since
u(Q−e) = 1+e v. This passes if Q r < V. Otherwise

    −(u Q−V)/(Q+V u) ≤ l < 0.

In particular 0 < r′ < r < u since
u Q−V = R e(T−e) = K e g < 1/4.

Drop A,C,D together, keeping B,E,f_A. Reflect the last
coordinate, so C = (bT,u,−1) and D = (1,0,be). As in
[064zt1](064zt1-two-slope-intervals.md) use the last coordinate
as slope after rescaling the second to one. In A⊥ and D⊥ the
vectors are (0,1,x) and (−be x,1,x). Put

    M = max(1/a,e/V),       U = max(u,g/(1+T v)),
    I_A = [−M,U],           I_D = [−M,U/V].

These intervals are strictly acute since M U < 1, using
U ≤ g < a and e g < 1/4. The slopes of the prescriptions
at A are 0,r,−1/a and at D are −e/V,r′/V,−1/(aV).
All fit. Projection from A⊥ to D⊥ divides slopes by V,
and the reverse keeps the slope. The common normal has
slope zero.

For c = 0 or e projection from the respective plane to C⊥
has slope map

    f_c(x) = ((u²+R T²−R T c)x + u)/(1+R T²+u(1+R T c)x).

The denominator is positive since u M < 1 and c < T.
The determinant is R T(T−c)Z > 0. The sign of f_c(x)−x
is that of

    (1+u x)(u−(1+R T c)x).

So each interval maps inside its own slope range. The fixed
slopes u and 1/Q of the two maps are the common normals
with C. They are in range since V < u Q. In the reverse
direction C to A preserves slope, and C to D gives

    ((T−e)x + e u)/(T V),

mapping I_A into I_D.

In C⊥ generate an interval from the images of I_A, I_D
and the projection of B, of slope g/(1+T v). The projection
of E is the common normal with A by CAE. Also f_A already
belongs to I_A. The entire generated interval has slopes in
I_A. It is acute by the return argument of 064zt1. Indeed
any generator projects into each of the two original intervals
with positive second coordinate, so has positive product with
all generators coming from them. Only one additional generator
was used. The theorem of [064s](064s-widening-all-sectors.md)
now gives the desired filling.

## 3. Positive l with Δ > 0

Return to the original coordinates. For l > 1/u the
two-star table in §2 has no negative entry. Suppose
0 < l ≤ 1/u. If Δ > 0 drop C,E, prescribing A,B,D,f_C.
Put

    H = (1+u²,−b T u,−b T),       J = (0,1,−u).

H is a common normal of C and E. Its products with the
four prescriptions are 1+u², Δ, 1+u²+R e T and Z(1+a²),
all positive. The two transverse vectors

    J,       J + (1+u²) C/(l Z)

belong respectively to C⊥ and E⊥, are perpendicular to H
and have positive mutual product. Each has nonnegative
product with every prescription, since both J and C do.
The two-star test passes.

## 4. Positive l with Δ < 0

Again 0 < l ≤ 1/u. Drop A,B,C keeping just −D and E,
using [064zj](064zj-axes-are-free.md). We check the short
words of [064zf](064zf-three-projections-suffice.md).

The oriented common normals of B,C and C,A and A,B are

    H₁ = (−b,1,v),       H₂ = (0,−1,u),       H₃ = (0,0,1).

All mutual products are positive. The projections of −D
at A,B are positive multiples of H₃,H₁ respectively, and
π_C E = H₂. The other three projections are

    U = π_A E  = (0,u l−1,l+u),
    V₀ = π_B E = (bP(1+v l),−P(1+v l),l+u),
    W = −π_C D = (−η,b P g u/Z,b(e+P g/Z)),

    η = 1−K T g/Z > 0,       h = 1−K g²/Z = (1+P v²)/Z > 0.

Both prescriptions have positive product with every Hᵢ.
Each of U,V₀,W does too. For U with H₁ use
u v−1+(u+v)l > 0, and for V₀ with H₂ use their signs.
This verifies the first two conditions in
[064zd](064zd-three-stars-by-inner-products.md). In particular
each prescription is strictly positive against the invariant
cone of 064zd §3. Hence any word with an endpoint projecting
to a common normal passes.

For the other words of length two, U·V₀ > 0 by signs, and

    U·W/b  = e u + T η l,
    V₀·W/b = e u − P h(1−g l).

Both are positive since e u = P u v > P and h < 1.
For length three we have

    U·π_B W/b = e u + T η l + P h(u l−1) > 0,
    V₀·π_A W > V₀·W > 0.

The remaining product U·π_C V₀ is a concave quadratic
in l with leading coefficient K T g Δ/Z. At zero its
value is |π_B H₂|². At 1/u, U is a positive multiple of
H₃ and the last coordinate of π_C V₀ is

    u + K g(g l−1)/Z > 0.

These tests include every word without repeated letters
up to reversal, since each plane has only one prescription
projecting to a direction other than a common normal.
The theorem of 064zf finishes the proof.
