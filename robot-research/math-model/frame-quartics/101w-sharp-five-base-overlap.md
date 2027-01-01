# The sharp five-base threshold for two prescribed rays

**Theorem, computer-assisted.** Let A,B be distinct real rays in
dimension three, with absolute inner product p between unit
representatives. There exists a list of at most five orthogonal
triples admitting **no** independent selection containing A,B and
meeting every listed triple if and only if

    p ≤ p₅,       0.6445796405805860 < p₅ < 0.6445796405805861.

An independent selection contains no perpendicular pair. The exact
definition of p₅ by a bivariate polynomial minimum is in §4.
At equality the obstruction is unique up to orthogonal maps and
relabelling, on restricting to the two rays and the five triples.
It uses **17 rays, exactly five geometric bases and eleven
additional perpendicular pairs**.

Consequently any two rays missed together by at most five required
bases of a real KS system have angle at least arccos p₅, about
**49.866°**. At the endpoint the five missed bases are disjoint.
The sharpness construction concerns two prescribed ones. Whether
the same angle is attainable inside a minimal KS system is a
separate question.

This continues [027f](../zero-arcs/027f-two-terminals.md) and
improves the upper bound 0.69 in
[027g](../zero-arcs/027g-five-contexts.md). The example of
[101v](101v-five-bases-beyond-composition.md) starts with two
choices in each triple. The obstruction attaining p₅ has a
different structure. Every step is forced.

## 1. One list of causes remains

Use unit vectors, choosing signs so A·B = p. For two already
selected rays C,D, write CD → H if they forbid two separate
members of a triple and H is the third. Expansion through that
triple gives

    C·D = (C·H)(D·H).                                        (1)

Conversely, assuming H differs from both causes, their projections
onto the plane perpendicular to H are nonzero and perpendicular by
(1). Completing H by these projections gives such a triple. If H
is a cause, the selection of H needs no new triple.

For p ≥ 0.644, the obstruction lists of 027g reduce to a single
possibility by [101x](101x-the-other-five-base-cases.md). The list
is `01-01-02-14-345`, with A,B labelled 0,1. In the last triple
use the slot blocked by X as the output Y. Thus

    AB → U,    AB → V,    AU → W,    BW → X,    VW → Y,    X ⟂ Y.   (2)

The labels give necessary equations even when different slots
initially refer to the same ray. Conversely any solution of these
equations gives an obstruction using at most five triples by the
construction after (1). When p ≥ 0.62, no step can be redundant,
since that would give a four-base obstruction above the sharp
threshold of [101t](101t-four-bases-and-a-prescribed-arc.md).

## 2. A criterion for the two final steps

At a unit pole P write a ray as P+S, suppressing normalisation,
where the slope S is perpendicular to P. In a step with P as one
cause and source slope S for the other, (1) says that the output
slope L satisfies |L|² = S·L. These are precisely the projections
of S onto lines, forming the circle of diameter from 0 to S.
A source nonperpendicular to P always gives an output
nonperpendicular to P by (1).

Assume p ≥ 0.62 for this section. Orient B,V,W with positive
pair products, justified below in §3. Write

    x = B·W,      y = V·W,      z = B·V.

The two source slopes at W have lengths with product
k = √((1−x²)(1−y²))/(xy) < 8 by the bounds x ≥ 0.43 and
y > 0.26 proved in §3. If either slope vanishes then the
perpendicular outputs are impossible. Otherwise let φ in [0,π]
be their angle. Thus k cos φ = z/(xy)−1. Put C = cos((π−φ)/3).

**Claim.** Perpendicular outputs from the last two steps are
possible exactly when

    (z+3xy)³ ≤ 27xy(1−x²)(1−y²).                              (3)

Indeed the final slopes must have dot product −1. Follow the
first source slope direction to its projection, then turn to
the negative of the second projection and finally to the negative
of the second source direction. The three turns have positive
cosines. Their sum is at least π−φ, and k times the product of
their cosines equals 1. Concavity of log cos therefore gives
k C³ ≥ 1.

Conversely three equal turns along a shortest arc give projections
with dot product −k C³. Rotate the first projection line
continuously until its projection is zero. Every intermediate
dot product is attained, including −1 if k C³ ≥ 1.

For 0 < k < 8, the inequality C ≥ k^(−1/3) is equivalent by
monotonicity of 4t³−3t on [1/2,∞) to

    4−3k^(2/3) ≤ −k cos φ = 1−z/(xy).

Cubing gives (3), and the zero-slope case is immediate.
Equality in (3) requires three equal turns.

Equivalently (3) reads

    G(x,y,z) = x²+y²+zxy+z²/3+z³/(27xy) ≤ 1.                 (4)

## 3. Minimising the earlier overlaps

Assume p ≥ 0.62. Use A as pole. Choose a unit direction e
of the slope of B. Put

    s = R² = 1/p²−1,           slope(B) = R e.

Write the direct output V and the two-step output W as

    slope(V) = R c n′,          c = e·n′ ≥ 0,
    slope(W) = R l n,           u = e·n ≥ 2l−1,

with unit directions n′,n and nonnegative lengths. When the slope
of W is nonzero, take the intermediate slope direction m of U.
We have l = (e·m)(m·n) ≤ (1+u)/2. Equality is attained for m
parallel to e+n when the sum is nonzero. This is the two-step
bound from [101t §4](101t-four-bases-and-a-prescribed-arc.md#4-opposite-two-step-chains).
The bound is automatic at l = 0. Thus

    x = (1+s l u)/√((1+s)(1+s l²)),
    y = (1+s l c(n·n′))/√((1+s c²)(1+s l²)),
    z = √((1+s c²)/(1+s)).

Throughout p ≥ 0.62 the three quantities are positive. Indeed
lu ≥ −1/8 and V,U have slopes on the same diameter circle,
at distance at most R. Since the slope of W is a projection of
that of U, we have lc(n·n′) ≥ l²−l ≥ −1/4.

For the x bound, use the nested-output estimate in
[101t §2](101t-four-bases-and-a-prescribed-arc.md#2-tools-for-the-weak-inequality).
At U the slopes of A,B are perpendicular with lengths a,b
satisfying ab ≤ 1/p−1. The slope of W lies on the diameter
circle for A. This gives x ≥ p(1−ab/2) ≥ (3p−1)/2 ≥ 0.43.
For y use s < 1.602. For l ≤ 0.8 the numerator is at least
1−s/4 and the denominator at most √((1+s)(1+0.64s)). For
larger l the numerator is at least 1−0.16s and the denominator
at most 1+s. Thus y > 0.26, as used in §2.

For the upper bound and equality classification it now suffices
to assume p ≥ 0.6445, so s < 1.41. The same estimates give
x > 0.46 and y > 0.30. On x ≥ 0.45, y ≥ 0.30 and 0 ≤ z ≤ 1
the function G is strictly increasing in x and y. For example
its x derivative is 2x+zy−z³/(27x²y). This is concave in z
and positive at both ends. The same test applies to y.

We may discard l ≤ (1−c)/2. In that case lc ≤ 1/8, so

    xy ≥ (1−s/8)² / ((1+s l²)√((1+s)(1+s c²))).

For c ≤ 0.7 use √(1+1.41c²) ≤ 1+0.43c by convexity and the
two endpoints. The convex function
(1+1.41(1−c)²/4)(1+0.43c) stays below 1.353. Hence xy > 0.322
and z > 0.64. For c ≥ 0.7 use l ≤ 0.15 to get xy > 0.27 and
z > 0.83. In either range the lower bound

    G ≥ (2+z)xy + z²/3 + z³/(27xy)

exceeds one, by monotonicity of the right side at xy ≥ 0.27.

For the remaining l,c we have u ≥ 2l−1 > −c. At fixed u minimise
n·n′ by taking the components perpendicular to e opposite. The
result uc−√((1−u²)(1−c²)) is increasing on [−c,1]. Thus both
x and y can be minimised simultaneously by taking u = 2l−1 and
these opposite components. The choices are attainable using the
bisecting direction m above.

## 4. The exact constant and the sharp example

Let α in [0,π/2] be the angle from e to m and let β in [0,π/2]
give the opposite turn from e to n′. Now n makes angle 2α with e,
l = cos²α and c = cos β. Put a = tan α and b = tan β. Define

    D = (1+a²)²,        E = 1+b²,
    d = D+s(1−a²),      e₀ = DE+s(1−a²−2ab),
    X₀ = 1+s,           Y₀ = E+s,          Z₀ = D+s.

Then x = d/√(D X₀ Z₀), y = e₀/√(D E Y₀ Z₀) and
z = √(Y₀/(E X₀)). Clear the positive denominator in (3) to obtain

    F(a,b,s) = (D Y₀ Z₀+3d e₀)³
               − 27d e₀(D X₀ Z₀−d²)(D E Y₀ Z₀−e₀²) ≤ 0.

Write F̂ = F/((1+a)²⁴(1+b)⁶) and include infinite endpoints
by continuity, using compact coordinates a/(1+a), b/(1+b).
The equivalence extends there since the cleared denominator,
divided by the same factors, stays positive.

**Definition.** On 0.62 ≤ p < 1, p₅ is the unique zero of

    min F̂(a,b,1/p²−1),       0 ≤ a,b ≤ ∞.

The exact checks in §5 prove existence and uniqueness. For p > p₅,
§§1–3 would require a nonpositive value of F̂, a contradiction.
For 0.62 ≤ p ≤ p₅ take a minimiser, with the directions and
lengths just described. This gives (3), hence the two last steps
of (2) by §2. For p < 0.62 the composition of two two-base
obstructions in [027i §1](../zero-arcs/027i-composing-pair-obstructions.md#1-adding-angles)
covers the entire range up to 4√2/9.

At p = p₅ the minimiser is unique and both a,b are finite and
strictly positive by §5. In §3 any strict improvement of x or y
would give F̂ < 0, so u = 2l−1 and the opposite components are
forced. With m the unique bisecting ray this fixes U,V,W up to
reflection. For the last two steps we have k C³ = 1 and
0 < π−φ < π by §5. Thus the two intermediate directions are
fixed by the unique shortest arc and three equal turns. Each
completed triple is fixed by its projections. This proves
uniqueness for (2) and hence for the full list by 101x.

## 5. Exact polynomial and geometry checks

Run `python3 -B check_fifth_chain.py` with assertions enabled in
this directory. The [checker](check_fifth_chain.py) uses integers
and rational intervals. To check the reduction to (2) also run
the commands in [101x](101x-the-other-five-base-cases.md).

Let p₋,p₊ be the displayed lower and upper endpoints for p₅.
For σ = 1/0.62²−1 substitute s = σ q/(1+q). Multiply F̂ by
(1+q)⁶. The coefficients of q⁰ through q⁵ are strictly positive
on the compact square. Dividing by σ⁶ q⁶ shows that F̂/s⁶
increases strictly with p on [0.62,1), starting at the limit
q = ∞. Its minimum is continuous and strictly increasing by
compactness. At p₋ the unscaled polynomial F evaluated at
a = 1.0960816063 and b = 1.1956788467 is less than −10⁻⁹.
At p₊ the whole square has F̂ > 0. These facts prove the bracket
and the definition in §4.

For the sign checks, given any positive σ, the coefficient of q⁶
in the same substitution is F̂(a,b,σ). In compact coordinates
each monomial aⁱ bʲ divided by the common factors is a product
of Bernstein basis functions divided by their binomial factors
of degrees 24 and 6. Check a table by positivity of all its
entries or halve a coordinate by de Casteljau subdivision,
alternating coordinates and checking both children.

At p₋ require positivity only outside the following rectangle.

    1.0960815 ≤ a ≤ 1.0960817,     1.1956787 ≤ b ≤ 1.1956790.

| Check | Nodes | Maximum depth |
|---|---:|---:|
| Each of the six lower q coefficients | 7 | 2 |
| F̂ at p₊ | 161 | 50 |
| F̂ at p₋ away from the rectangle | 165 | 52 |

Every minimiser at p₅ therefore lies in the rectangle.
For p in [p₋,p₊] there the second derivatives of F satisfy

    Fₐₐ > 25·10⁶,    Fᵦᵦ > 6·10⁶,    |Fₐᵦ| < 5·10⁶,

by bounding each differentiated monomial at its two extreme
corners. Thus F is strictly convex in a,b on that rectangle.
At p₅ it has minimum zero there, so the minimiser is unique.

Finally the checker encloses all 17 rays at equality using the
rectangle. Write f,g for unit directions of the B slope and
the negative V slope at W. The checks give −0.76 < f·g < −0.75
and 0.69 < C < 0.70, using C = (3+z/(xy))/(3k) at equality.
The two intermediate directions are along 2C f+g and f+2C g.
Use lengths C times those of the corresponding source slopes,
with the second direction negated for the slope of Y. Complete
each triple as after (1). All absolute dot products between
distinct indices are below 0.94. Except for the fifteen
within-triple pairs and eleven perpendicularities in (2), they
exceed 0.05. Listing triangles gives just the five triples.

The counts of selections for terminal states 00, 10, 01 and 11
are respectively **126, 21, 26 and 0**. Deleting any one required
triple or dropping any one additional perpendicular constraint
admits state 11, by direct enumeration.
