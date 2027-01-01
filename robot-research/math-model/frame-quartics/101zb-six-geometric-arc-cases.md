# Six geometric cases for the five-base arc bound

This proves the last two rows of
[101za §3](101za-the-five-base-arc-bound.md#3-the-24-patterns).
Keep its notation A,B,p,p₀ and q. Both endpoints have positive
products with every available ray, using the orientations of
101za. A pair has a source somewhere on the arc. We can assume
none of the available rays lies on that arc.

For three unit vectors P,Q,R use T(P,Q,R) for the condition

    (P·Q)²+(Q·R)²+(R·P)²+2(P·Q)(Q·R)(R·P) ≤ 1.

As in [101x §2](101x-the-other-five-base-cases.md#2-four-patterns-with-the-same-initial-links),
this is necessary when they block three separate slots of a
basis. Equivalently, **with arbitrary nonzero lengths**, the
Gram determinant identity gives

    det(P,Q,R)² ≥ 4(P·Q)(Q·R)(R·P).                          (1)

If R is a source on the arc and (1) holds, it also holds with
R replaced by at least one of A,B. Indeed for P·Q ≤ 0 this
is immediate from the signs. For P·Q > 0 the strict reverse of
(1) at both endpoints would hold on every positive combination,
by the triangle inequality and

    √(x₁y₁)+√(x₂y₂) ≤ √((x₁+x₂)(y₁+y₂))

for nonnegative entries. We only use this replacement as a
necessary inequality.

## 1. Five patterns in one coordinate system

Patterns 11, 12, 15, 20, 21 have pairs 01, 23, 45, 67, and
a final context 89 for the first three or 89a for the last two.
Here a in a context denotes vertex 10. The common extra edges
are

    02, 04, 16, 27, 35.

Use the unit rays e = 0 and f = 2 as two axes. Both are light.
For example e blocks 2 and 4 leaving 3 and 5, which are
perpendicular. Similarly f blocks 0 and 7. Thus for the
remaining axis n,

    q(n) = p−q(e)−q(f) > 0.0145.

Choose n so both endpoint products with it are positive. Take
coordinates along e,f,n. Up to positive scale the endpoints are

    A ∝ (a,b,1),     B ∝ (u,v,1),       0 < a,b,u,v < 70.

The upper bound follows because each original n component
exceeds 0.0145. Exchange endpoints to take a ≤ u. In this chart
the arc is the line segment joining the two points in the
plane at height one.

Use letters X,Y for rays 1,3 respectively. Since X is the
direction of a pair source projected perpendicular to e, and
likewise Y at f, we may write

    X = (0,x,1),      min(b,v) ≤ x ≤ max(b,v),
    Y = (y,0,1),      min(a,u) ≤ y ≤ max(a,u).

Rays 4,7 are respectively perpendicular to e,f, and hence have
representatives

    4 = (0,z,1),       7 = (w,0,1).

To see why their last coordinates are nonzero use the source
of 45 and the edge 35. For the source (i,j,1) of 45, taking
the product with Y sees only ray 4, giving

    1+i y = (1+j z)/(1+z²).

The positive left side rules out a zero last coordinate of 4
even before rescaling, since then 4 would be along f and
perpendicular to Y. Likewise for 7 by the source of 67 and
edge 16. Thus each of the following equations holds for
some source (i,j,1), allowed to differ between equations,

    (1+i y)z²−j z+i y = 0,       (1+j x)w²−i w+j x = 0.       (2)

In particular z,w > 0. Both equations are affine in the source,
so for each equation some endpoint makes the left side
nonpositive. From the discriminants we can further bound

    x ≤ max Φ(i,j),        y ≤ max Φ(j,i),
    Φ(i,j) = (√(1+i²)−1)/(2j),

with each maximum over (a,b) and (u,v). For each endpoint
with Δ = j²−4i y(1+i y) ≥ 0 take the interval

    2i y/(j+√Δ) ≤ z ≤ (j+√Δ)/(2(1+i y)).

Use the interval hull for z, and the same rule with i,j
interchanged and x in place of y for w. These bounds are
valid for a box of endpoints by using the smallest possible i,y
and the largest possible j. This decreases the quadratic on
z ≥ 0. The checker uses the corresponding rule for w.

## 2. Last-context inequalities

Write E = (i,j,1) for one endpoint. The remaining contacts
and tests are as follows.

| Pattern | Additional edges | Test |
|---|---|---|
| 11 | 18, 39 | T(X,Y,E) |
| 12 | 18, 49 | T(X,4,E) |
| 15 | 48, 79 | T(4,7,E) |
| 20 | 18, 39, 4a | T(X,Y,4) |
| 21 | 18, 49, 7a | T(X,4,7) |

In the first three rows the two indicated rays and the source
of 89 block its completed triple, so the endpoint replacement
after (1) applies. In 20 and 21 use the actual full context.

The tests reduce by (1) to nonnegativity of the following
expressions, in row order.

    D(i,j,x,y),   H(i,j,x,z),   D(i,j,z,w),   H(y,0,x,z),   H(w,0,x,z),

    D(i,j,x,y) = (i x+j y−x y)²−4(j x+1)(i y+1),
    H(i,j,x,z) = i²(x−z)²−4(1+x z)(j x+1)(j z+1).

Once the ranges in §1 are known, **only the four corners**
of the rectangle of the last two arguments need checking.
D is convex separately in either of those arguments. In H
either the same applies or the leading coefficient is negative.
In the latter case the linear coefficient is nonpositive,
so the expression is nonincreasing on the nonnegative axis.
Apply the endpoint rule successively in the two variables.

## 3. Pattern 13

This has pairs 01, 23, 45, 67, 89 and extra edges

    02, 04, 16, 18, 27, 39, 58.

Now use e = 0 and f = 1 as the first two axes. In this section
all vectors are unit. Denote rays 2 and 8 by C,V. They are
light by the contacts. Use the source of 01, a positive
combination of e,f, to see that C has positive f component
and V positive e component. Choose the normal so the last
component of C is positive. Exchange endpoints if necessary
so that

    A = (a,b,c),        B = (u,v,−d),     c,d ≥ 0,
    C = (0,x,y),        V = (h,0,w),      x,y,h > 0.

The opposite signs on the normal are possible by the source
of 01. Neither y nor w is zero by distinctness. Put
AC = A·C, BC = B·C, AV = A·V, BV = B·V. The four products
are positive, and by the light bounds

    AC BC < 0.315,            AV BV < 0.315.

Use the source of 67 in T(f,C,E), and that of 45 in T(e,V,E).
Again replace the sources by endpoints. In coordinates the
two tests read

    4x b AC ≤ y² a²    or    4x v BC ≤ y² u²,
    4h a AV ≤ w² b²    or    4h u BV ≤ w² v².

For the other two pairs take their actual sources P,Q on 23,89
respectively. The line of ray 3 is the projection of P onto
C⊥. Ray 9 is similarly the projection of Q onto V⊥. Their
perpendicularity requires

    F(P,Q) = P·Q − (P·C)(Q·C) − (P·V)(Q·V) + y w (P·C)(Q·V) = 0.

By bilinearity at least one endpoint evaluation is nonpositive.

* For w > 0 the mixed evaluations are positive since
  p−AC BC−AV BV > 0.0145. Also BC ≤ x v and BV ≤ h u,
  so F(B,B) > 0. We must have F(A,A) ≤ 0.
* For w < 0 the diagonal evaluations are positive by the Gram
  determinant of P,C,V. Indeed for unit P equal to either
  endpoint, F(P,P) ≥ (yw)²−yw(P·C)(P·V) > 0. We need
  F(A,B) ≤ 0 or F(B,A) ≤ 0.

For an additional enclosure of the same evaluation, write

    j(P) = y P₂−x P₃,       k(Q) = w Q₁−h Q₃,

using coordinates numbered 1,2,3. Expanding the projections
gives

    F(P,Q) = P₁ w k(Q) + Q₂ y j(P) + x h j(P) k(Q).

## 4. Replay

Run the C++ command in
[101za §5](101za-the-five-base-arc-bound.md#5-replay) to check
both sets of inequalities with
[check_arc_geometry.cpp](check_arc_geometry.cpp).

The verifier uses integer intervals at scale 2²⁶ with outward
rounding, products in signed 128-bit arithmetic and integer
comparison to correct square-root guesses. For any box it can
reject if no test survives or if the endpoint conditions fail.
It checks both p ≥ p₀ and ‖A−B‖² ≤ 2(1−p₀) with unit endpoints.

For §§1–2 start with [0,70]⁴ in a,b,u,v. Split in a coordinate
of largest width relative to one plus its lower endpoint,
using integer division in the score.

For §3 put

    (a,b) = cos θ (cos α,sin α),      c = sin θ,
    (u,v) = cos ψ (cos β,sin β),      d = sin ψ,
    (x,y) = (cos ξ,sin ξ),           (h,|w|) = (cos η,sin η).

Use the tangents of the half angles α,β,θ,ψ,ξ,η in that
order. Each is in [0,1], with [0,1/2] sufficient for θ,ψ
since p ≤ cos(θ+ψ) gives c,d < 0.8. For w positive, exchange
axes e,f and rays C,V if necessary to take a ≤ b, giving
tan(α/2) ≥ √2−1 > 0.414. For w negative the analogous
exchange along with normal reversal and endpoint interchange
allows c ≥ d. Split cyclically in the six coordinates.

Both searches bisect at integer midpoints, covering the parent
by two closed children. Running out of precision aborts the
check.

| Cases | Boxes visited | Maximum depth |
|---|---:|---:|
| 11, 12, 15, 20, 21 | 76459 | 48 |
| 13 with w positive | 86155 | 37 |
| 13 with w negative | 467117 | 46 |

Every branch closes. This proves all six exclusions.
