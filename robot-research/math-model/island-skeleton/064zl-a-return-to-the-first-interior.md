# A return to the first interior

**Theorem.** Type 8 of [064q](064q-witness-types.md) is
impossible at every order. Five independent real rays
A,B,C,D,E meet every listed basis except F. The first
three block different axes of F and D,E block none.
The three projected right angles

    ABD,     BAE,     CAD

suffice for colourability. All perpendicular pairs count.

The proof uses two or three stars. A [hand alternative](064zzm-a-factor-for-the-first-return.md)
finishes §6 without coefficient checks. The original arithmetic
consists of six polynomial expansions with positive coefficients.
The substitutions and a one-second [check](return_signs.py)
are in §7. There is no search over configurations.

## 1. Coordinates

We can suppose the system uncolourable. By
[064zb](064zb-three-blockers-span.md) the blockers span.
Orient coordinates and scale representatives to write

    A = (1,0,0),    B = (1,b,0),    C = (−bt,u,1),     b > 0,
    D = (1,0,−bm),  E = (1,b,−bz).

The last row follows from ABD and BAE. The parameters
t,m,z are nonzero by independence and distinctness. We can
take u positive by reflection. Indeed u = 0 would give
ABC, hence ABC,BAE,CAD which is the excluded
[type 1](064zc-two-intersecting-witnesses.md).

Write the three axes of F as

    f_A = (0,a,1),   f_B = (b,−1,a),   f_C = (1+a²,b,−ab).

Here f_A has both its displayed nonzero slots. If either
vanished, one of the first two axes would be perpendicular
to both A,B. Put

    L = 1+u²,        t = (u−a)/(1+a²),     g = u−t ≠ 0,
    b² m t = L.

These identities follow from C perpendicular to f_C and
CAD respectively. Also B·C = bg. Thus m,t have the same
sign. Completing the square or using the discriminant in a,

    (u−√L)/2 ≤ t ≤ (u+√L)/2,     4t(t−u) ≤ 1.

Use the abbreviations

    p = 1/√(1+b²),     P = p² = mt/(L+mt),    K = 1−P,
    α = P/m = t/(L+mt),           j = Pu + Kt = α(L+mu),
    Z = C·C = L(m+t)/m.

## 2. First reduction by dropping A,B

Use the two-star inequalities of
[064m §2](064m-five-for-one-miss.md). For two columns of
slopes with transverse overlap q > 0 one needs

    1 + x y > 0        within each column,
    1 + q x y > 0      across the columns.

Throughout, dropping two centres keeps the other three
prescribed. For A,B or A,B,C we need no prescribed axis by
[064zj](064zj-axes-are-free.md). For a blocker and an interior
we also prescribe the axis of the dropped blocker.

With common normal H = (0,0,1), take transverse unit vectors
(0,1,0) and p(−b,1,0) in the two planes. The overlap is p.
The slopes are

                 A         B
    C            u         j/p
    D            0         p/m
    E           −1/z       0.

The products not involving E satisfy the strict inequalities.
Indeed the three numbers to check are

    1+uj,        1+j/m,       1+αu.

For t > 0 all are positive. For t < 0 put T = −t, M = −m.
Then 4T(u+T) ≤ 1, j ≥ −T and α ≥ −T. If j > 0 we have
M > L/u and j < u, giving j/M < 1.

So one of u/z, j/z, α/z must be at least one. In particular

* for t > 0 we have **0 < z ≤ max(u,j)** since j > α > 0,
* for t < 0 either **0 < z ≤ u** or **−T ≤ z < 0**.

## 3. Other two-star tests

Here are the tables used below. In each, a factor in the
heading multiplies the whole column. For B,E the common
normal is p(−b,1,0) and the overlap is q = 1/√(1+Kz²).
The transverse vectors are H and q(H+bPz B).

                 B          E, factor q
    A            0          −pz
    C            p/j        p(1+Kgz)/j
    D            m/p        m/p−pz
    f_B         −pa         −pa.

For A,D use common normal (0,1,0) and the transverse
vectors H and q(H+bm A) with q = 1/√(1+b²m²).

                 A          D, factor q
    B            0           m
    C            1/u        −u
    E           −z           m−z
    f_A          1/a         1/a.

For C,D put

    J = (−bm,−u,−1),    U = 1+b²m²,    V = J·J = U+u²,
    ρ = V/L,        Q = ρ/U = (m+t)/(mL+t).

Use the normal J/√V and transverse vectors

    (0,−1,u)/√L,         (bmu,−U,u)/√(UV).

Their overlap is √Q. The table gives raw values R,S with
actual slopes R/√ρ, S/√U.

                 C                          D
    A            0                         −u
    B            ρ/(m+u)                    V/(m+u)−u
    E            ρ(1+uz)/(m+u−z)            V/(m+u−z)−u
    f_C          f                          f

    f = (1+ua)/(u−a).

For example, the D column is −u − V Y/(J·X) on a vector X
whose second coordinate is Y. The last row uses f_C in C⊥
and b²mt = L. The required products of two raw entries must
be greater than **−ρ** within the C column and **−U**
in every other case. Each table will only be used where
its denominators are nonzero.

## 4. The branch t < 0

Recall T = −t, M = −m. We have a > u and g = u+T.

If z > 0 and j < 0, the B,E columns are nonpositive, so
we are done. If z > 0 and j ≥ 0, then M ≥ L/u > u.
Both C,D columns are nonpositive instead.

Otherwise put y = −z with 0 < y ≤ T. If M > u+y, both
C,D columns are nonpositive since uy < 1 and f < 0.
If M ≤ u+y we have

    M y ≤ (u+T)T ≤ 1/4,        L−Mu ≥ 1−uy ≥ 3/4.

Thus j < 0 and 1−Kgy > 0. In the B,E table the only
positive entries before the factor q are at most py,
all in the E column. The negative magnitudes are bounded
by the largest of p/|j|, M/p and pa. Multiplying by py gives

    P y/|j| = M y/(L−Mu) < 1,      M y < 1,      P a y < 1.

The last uses aT = a(a−u)/(1+a²) < 1. This covers t < 0.

## 5. Criteria for t > 0

Now m,z are positive. We have ut < L, since
t ≤ (u+√L)/2. Also t/L ≤ 3/4 since u/L ≤ 1/2.
We record three consequences of the tables and one
three-star test.

**B,E.** These stars work if

    m z < 1+Kz²,
    m a < 1                when a > 0,
    P |a| z < 1+Kz²       when a < 0.                              (1)

Indeed 0 < 1+Kgz since either g > 0 or z ≤ j < t and
4t(t−u) ≤ 1. The positive entries before the factor q,
apart from a possible p|a|, are at most m/p. For the C row
this uses j/α = L+mu and Kgz ≤ u² when g > 0, since then
z ≤ u. The negative entries before the factor are bounded
in magnitude by pz in the E column or pa in either column
when a > 0. The conditions follow by multiplication.

**A,D.** These work under either condition

    a < −1/u   and z < u,        or        a > 0, ma ≥ 1 and z < a. (2)

In either case m u < U by ut < L. In the first case
the positive entries are bounded by 1/u in A and m in D
before the factor. All negative magnitudes are at most u
and strictly smaller in A. In the second case a < u,
the positive entries are at most 1/a ≤ m in A and m in D,
and the only negative entry in A has magnitude z < a.

**C,D.** Define

    R₀ = m(mL+t+u³)/(m(1+2u²)+tL).

If z < min(m,R₀), the B,E rows are positive in both
columns, with the E entries largest. This follows from
U > mu. The negative −u in the D column passes against
both E entries precisely when

    z < m,      z < (m+u(1−Q))/(1+Qu²) = R₀.

For f > 0 the only extra condition is uf < U, which by
substitution is equivalent to **a < m(1+a²)**. For f < 0
we have |f| < u. Thus the only additional check is

    |f|(1+uz) < m+u−z,

from the C column. In applications with f < 0 we only
need z = u, when this reads |f|L < m.

**A,B,C.** A sufficient test is

    u > α,       Z(z−α) > (1+αu) max(0,z−g),
    Z z > (1+j/m)(z−g),                                           (3)
    Z z² > (z−j)(z−g),       Z(1+z²) > (z−u)(z−g).

Here is the derivation. Use [064zd](064zd-three-stars-by-inner-products.md)
and [064zf](064zf-three-projections-suffice.md). Write
W = (0,1,0), W′ = p(−b,1,0). Use common normals

    H_A = (j/p)H − W′,     H_B = uH − W,     H_C = H.

They have positive mutual products. Orient the prescriptions
as D′ = H−A/(bm), E′ = H−B/(bz). Both have positive
products with all the H's, using j > α. With P_X denoting
projection onto X⊥, the products against P_X H_X are

                     D′                    E′
    P_A H_A          j/p                   j/p+p/z
    P_B H_B          u−α                   u
    P_C H_C          1−1/L                 1−(1−g/z)/Z.

These are positive by (3).

Of the six projected prescriptions, P_A D′ and P_B E′
are H and P_C D′ is u H_B/L. Any product involving these
passes by invariance of the cone in 064zd §3. The others are

    X = P_B D′ = H + (p/m)W′,
    Y = P_A E′ = H − W/z,
    V′ = P_C E′ = E′ − (1−g/z) C/Z.

By 064zf it suffices to check their pair products directly
and with the one remaining projection inserted. They are

    X·Y       = 1−α/z,
    X·V′      = 1−(1+j/m)(1−g/z)/Z,
    Y·V′      = 1+1/z²−(1−u/z)(1−g/z)/Z,
    X·P_C Y   = 1−α/z−(1+j/m)(1−u/z)/Z,
    X·P_A V′  = 1−α/z−(1+αu)(1−g/z)/Z,
    Y·P_B V′  = 1−(1−j/z)(1−g/z)/Z.

All are positive by (3). For the fourth use u > α, z > α
and Z = L(1+t/m) > 1+j/m, the last since j = α(L+mu)
and u t < L, or directly

    m(Z−1−j/m) = m u² + L t − j > 0

using j = t + P(u−t) and P/m = α < u.

## 6. Remaining sign cases

### Case I. 0 < t < u

Here 0 < g,j < u and 0 < z ≤ u. We have α < u.
The last inequality of (3) follows from Z > u², and
the third from Z > 1+j/m. The fourth holds whenever
**z ≥ g or z ≥ 1**. In the first case divide by z²
and use 1−g/z between zero and one. In the second,
if both factors on the right are negative their product
is less than u².

First take m < 1. Then K > 1/2, so m z < 1+Kz².
If a < 0, (1) holds since

    P |a| z < t |a| u/L ≤ (1+u/2)u/L < 1.

Here t |a| = (u+|a|)|a|/(1+a²). For a > 0 the only case
left by (1),(2) has z ≥ a ≥ 1/m > 1. Now g > a since
g = a(1+ua)/(1+a²), so g > α. Thus (3) holds, using
Z > 1+αu.

For the hand proof, continue with
[064zzm](064zzm-a-factor-for-the-first-return.md).

Next take m ≥ 1. If z ≥ min(m,R₀), then z ≥ min(1,g),
because

    R₀ = m + (g−m) m u²/(m(1+2u²)+tL).

By checks 1 and 2 of §7, for r equal to m or R₀,

    Z(r−α) > (1+αu) r.

As Z > 1+αu, the same holds for z. Thus (3) applies.

This leaves z < min(m,R₀). If f > 0 use C,D since
a < m(1+a²). If f < 0 then a < −1/u. By (2) we only
need z = u, and by C,D we only need m ≤ |f|L < uL.
As m ≥ 1, this gives u > 27/40. By check 3 of §7,

    Z(u−α) > (1+αu)t.

This gives (3) at z = u. Equality f = 0 would give
g = 0, already excluded.

### Case II. t > u

Here −1/u < a < 0, f > 0, g < 0 and 0 < z ≤ j < t.
Since |a|t < 1, (1) leaves only m z ≥ 1+Kz². Thus
m > 4/3. Indeed m ≤ 4/3 would give K ≥ 1/2 by t/L ≤ 3/4,
so m² < 4K. Also C,D leave only z ≥ R₀, since R₀ < m
and a < 0.

Now u > 4/5. Otherwise use

    t ≤ u + 1/(2+2u)

by the discriminant in §1. At fixed u,m the value R₀
decreases with t, while j increases. Check 4 of §7
gives R₀ > j even at this upper endpoint, impossible.

Thus α < u. Indeed α ≤ t/L and t−u ≤ 1/(2+2u) < u³.
Checks 5 and 6 give

    u² R₀ > t−u,       Z(R₀−α) > (1+αu)(R₀+t−u).

These continue to hold for z ≥ R₀ since Z > 1+αu.
As j < t and Z = L(1+t/m), the first implies
Z z > (1+j/m)(z−g), and the second gives the first
line of (3). The last two inequalities of (3) follow
from z ≤ j and Z z > z−g respectively. This finishes
the proof.

## 7. Six sign checks by expansion

Each row reduces to positive coefficients in the numerator
and denominator. For the first two use m = 1+x, u = t+y,
where x,y ≥ 0 and t > 0. For the third use m = 1+x,
u = 27/40+y, t = u/(1+h). For the last three use
m = 4/3+x. In row 4 take u = (4/5)/(1+y) and
t = u+1/(2+2u). In rows 5,6 use u = 4/5+y and
t = u+1/((2+2u)(1+h)). All new variables x,y,h
are nonnegative.

The table gives the numbers of terms after cancellation.
In rows 1,2 some positive term on each side uses only t.
In all other rows both constant coefficients are positive.

| Check | Positive expression | Numerator | Denominator |
|---:|---|---:|---:|
| 1 | Z(m−α) − (1+αu)m | 45 | 11 |
| 2 | Z(R₀−α) − (1+αu)R₀ | 142 | 53 |
| 3 | Z(u−α) − (1+αu)t | 48 | 22 |
| 4 | R₀−j | 36 | 27 |
| 5 | u²R₀+u−t | 69 | 33 |
| 6 | Z(R₀−α) − (1+αu)(R₀+t−u) | 216 | 132 |

Run `python3 -B return_signs.py` with SymPy and assertions
enabled. Only rational operations on polynomials are needed.
