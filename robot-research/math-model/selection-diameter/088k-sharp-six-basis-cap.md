# The sharp six-basis cap threshold

**Theorem, computer-assisted.** For any pole h and at most six
orthonormal triples of real rays in dimension three, an independent
set can meet every triple using only rays of squared height

    xᵢ = (h·vᵢ)² ≥ D₆ = 0.07246310448820847626328659… .

Use unit vectors and impose all perpendicularities, including
across triples. Section 3 defines D₆ exactly. This is the best
possible guarantee. In a ray-critical uncolourable family of
unrestricted order the minimum radius of a closed cap meeting
all but six geometric bases is therefore exactly

    asin √D₆ = 15.61605607325…°.

The previous bounds in
[088i](088i-six-bases-above-thirty-one-degrees.md) were
0.0722 and 0.0724632. The new ingredient is a weighted sum of
turns around several overlapping cycles. At a proposed optimum
we balance the derivatives on each pair of rays. A single
quadratic inequality then certifies the optimum globally.

## 1. Reductions

Call a slot low if its squared height is strictly below D₆.
Use the slack upper bound U = 7247/100000. Every five triples
are soluble by [088h](088h-sharp-five-bases.md), so a failure
needs all six, distinct. Take the sole available ray of any
unmet triple where one exists. Remove the triples hit and
exclude all perpendicular rays. The four-context lemma of
[027e](../zero-arcs/027e-propagating-margins.md) applies as
soon as we have at most four triples and at least two available
slots in each.

**A forced ray Z.** Its squared height exceeds 1−2U. By the
pole shift in 088i §1 every original low ray and every ray
perpendicular to Z has new squared height at most

    (1−√((1−U)(1−2U))+√2 U)/2 < 53/500.

If further forcing ends in a blockage, all five remaining triples
must be used. The four further forces and the blocked triple
are excluded by the 53 certificates of 088h §3. They use the
larger threshold 53/500 and require only that the indicated
initial exclusions lie below that threshold at the same pole.

The remaining possibility with a force has five unmet triples,
each with at least two options. Take the 24 obstruction patterns
of [027g](../zero-arcs/027g-five-contexts.md). Each pair has
its missing normal either low at h or perpendicular to Z.
At least one must need the latter explanation since the five
triples at the original pole admit a selection by 088h. Two
pairs of the latter kind cannot share a slot. Their other slots
would both be the projection of Z perpendicular to the shared
slot, as rays. This projection is nonzero because the triples
are unmet.

All **493** assignments are excluded by quadratic certificates
of the form in 088i §3. To the projections Yᵢ of h onto the
available rays add the projection z onto Z. Use z·(z−h) = 0
and ‖h−z‖² ≤ 2U. For an omitted normal the projection of h
is h−Yᵢ−Yⱼ. Either use the bound U on its squared norm or
set its product with z to zero as prescribed. The factor two
in the bound on h−z is implemented by giving a zero vector
the same weight as h−z.

**No forces.** When at most three triples are reduced to pairs,
the angular argument in 088i §1 still works with U. With four
or more pairs we have the same 869 patterns as 088i §2, since
every five contexts admit a solution. Of these, **867** are
excluded by integer forms at U using 088i §3. The four-way
split S may use the order and same-side information of any
earlier W split on the path. Two patterns with six disjoint
pairs remain.

## 2. A lower bound from three paths

In both remaining patterns use pairs 01, 23, 45, 67, 89, ab,
with a = 10, b = 11. The following four paths together give
the entire required graph of perpendicularities, including
the pairs. The first is a path of three edges, say wxyz. The
others join w to y, x to z and w to z, respectively.

| Pattern | wxyz | P | Q | R |
|---:|:---|:---|:---|:---|
| 48 | 2018 | 2541 | 067ab8 | 2398 |
| 63 | 5206 | 5410 | 238976 | 5ab6 |

Here and below the pattern numbers follow the zero-based
enumeration in 088i. Orient each unit ray towards h. For an
oriented edge ij, write the change of azimuth about h as π
plus a signed turn of absolute value

    δᵢⱼ = acos √(xᵢ xⱼ / ((1−xᵢ)(1−xⱼ))).

This follows directly from vᵢ·vⱼ = 0. Let α,β,γ denote the
absolute turns on wx, xy, yz. Write p,q,r for the sums of
absolute turns along P,Q,R.

We use the following bounds on the **actual** heights under
the assumption that every pair has a normal of squared height
at most U. Each bound comes from a form as in 088i §3 with
the contrary weak inequality appended. The checker records
additional bounds in the same way for §4.

* Each of the four heights on wxyz exceeds 1/4. The sum on each
  of its edges exceeds 7/10, so each turn there is below π/3.
  Indeed 3xᵢxⱼ > 3(1/4)(7/10−1/4) > 1−xᵢ−xⱼ.
* At x, the two neighbours on wxyz lie on opposite sides of the
  line projecting h into x⊥. At y this also holds for pattern 48.
  In each case we exclude the two inequalities
  Yᵢ·Yⱼ ≥ ‖Yᵢ‖² and Yᵢ·Yⱼ ≥ ‖Yⱼ‖² separately for these
  neighbours i,j. At least one would hold on the same side
  by 088i §3, including the boundary.
* In pattern 63 we have x₂ < x₆, hence γ ≤ β by the turn
  formula at the common ray 0.

The side of a neighbour at a vertex is the sign of its component
along the cross product of h with the vertex. Thus opposite sides
for the incoming and outgoing neighbours give **equal signs**
of the turns along the path. Reflect if needed so the three
signed turns are α,β,εγ. Here ε = 1 for 48, and ε can have
either sign for 63. We have 0 ≤ β+εγ and
0 ≤ α+β+εγ < π.

Compare paths with the same endpoints. Each edge contributes
π in addition to its signed turn. For P and Q the competing
two-edge paths have opposite parity to them. For R the three-edge
path has the same parity. Taking the smallest possible absolute
difference modulo 2π gives

    p ≥ π−α−β,       q ≥ π−β−εγ,       r ≥ α+β+εγ.

Consequently for any A,B > 1,

    F = Ap+Bq+r + (A−1)α + (A+B−1)β + (B−1)γ ≥ (A+B)π.       (1)

For ε = −1 the lower bound even gains 2(B−1)γ. Denote the
positive coefficient of δᵢⱼ in F by cᵢⱼ.

## 3. Balancing the derivatives

For each pattern we will find a critical value D and heights
Hᵢ. Write

    H₂ᵢ + H₂ᵢ₊₁ = 1−D              for i = 0,…,5.

Evaluate all turns at H and impose three equations

    p+α+β = π,        q+β+γ = π,        r = α+β+γ.            (2)

Define the following two quantities at each vertex

    dᵢ = Σⱼ cᵢⱼ cot δᵢⱼ,           λᵢ = dᵢ/(2Hᵢ(1−Hᵢ)).

Since the derivative of F in coordinate i is −λᵢ, impose

    λ₂ᵢ = λ₂ᵢ₊₁                     for i = 0,…,5.           (3)

Equations (2) and (3) give nine equations for D,A,B and the
six even heights. Use the unique root within 10⁻²⁸ in each
coordinate of the corresponding row of
[turn_parameters.txt](turn_parameters.txt), scaled by 10⁻⁴⁵.

| Pattern | D | A | B |
|---:|---:|---:|---:|
| 48 | 0.072463104488208476… | 1.402286… | 1.077771… |
| 63 | 0.072502943918595910… | 1.378625… | 1.008125… |

**D₆ is D for 48.** For 63 we have D > U. The root check uses
the interval argument of [088j §4](088j-sharp-six-base-overlap.md).
It bounds the full Jacobian on the box, verifies invertibility
for every matrix in that enclosure by interval elimination, and
bounds every corresponding Newton step from the centre by less
than the radius. The same applies to the averages of Jacobians
on segments. Existence follows by the fixed point argument of
088j and uniqueness by applying the averaged Jacobian to the
difference of two roots.

The elementary functions in this test use integer intervals.
With x,y squared heights the cotangent is √(xy/(1−x−y)).
Compute δ as twice the arctangent of

    √(1−x−y)/(√((1−x)(1−y)) + √(xy)).

Use Machin's formula for π. For arctangent and inverse hyperbolic
tangent the checker uses 180 terms with an absolute geometric
tail bound below 10⁻⁶⁰ at all arguments.


## 4. A global upper bound with equality at the balanced heights

This step rules out departures far from the critical point as
well as small perturbations. Use the actual heights x, with
each omitted normal of squared height at most min(U,D).
Set uᵢ = xᵢ−Hᵢ. We have bounds from §2

    lᵢ ≤ xᵢ ≤ hᵢ,               Hᵢ strictly between lᵢ and hᵢ,
    xᵢ+xⱼ ≤ mᵢⱼ                 for each of the six pairs,
    xᵢ+xⱼ ≥ sᵢⱼ                 for each additional contact.

The file gives the bounds as integer hundredths. The checker
verifies the forms for them before using them.

### Two one-variable estimates

Put

    g(x) = ½ log((1−x)/x),      f(z) = acos(exp(−z)).

Then δᵢⱼ = f(g(xᵢ)+g(xⱼ)). The following observation gives
quadratic estimates without subdividing a twelve-dimensional box.
The divided remainder of a function about a fixed point t,

    [G(x)−G(t)−G′(t)(x−t)]/(x−t)²,

is the integral of (1−r)G″(t+r(x−t)) for 0 ≤ r ≤ 1.
Thus it has the same monotonicity as G″.

Write Δᵢ = g(xᵢ)−g(Hᵢ). Since g″ is decreasing,

    Δᵢ ≤ g′(Hᵢ)uᵢ + Kᵢ uᵢ²,                                   (4)

where Kᵢ is the divided remainder of g at lᵢ about Hᵢ.
We also have

    Δᵢ = −(aᵢ+eᵢ)uᵢ,          |eᵢ| ≤ bᵢ.                      (5)

Here aᵢ and bᵢ are the midpoint and half-width of the interval
from 2 to the larger of the two secant slopes of −g from Hᵢ
to lᵢ and hᵢ. Indeed −g′ = 1/(2x(1−x)) is convex with minimum
2, so the secant slope, an average along a segment starting at
Hᵢ, is itself convex as a function of its other endpoint.

For f the second derivative is −cot(f)csc²(f), negative and
increasing on z > 0. For a pair we just use its tangent at
z₀ = g(Hᵢ)+g(Hⱼ). For any additional contact take

    s = max(sᵢⱼ, lᵢ+lⱼ),
    Z = max(g(lᵢ)+g(s−lᵢ), g(s−lⱼ)+g(lⱼ)).

Then g(xᵢ)+g(xⱼ) ≤ Z. First decrease the heights to sum s
while respecting the lower endpoints. For fixed sum s < 1,
the log expression is half the logarithm of
1+(1−s)/(xᵢxⱼ), largest at an endpoint. The checker verifies
Z > z₀. Let Cᵢⱼ be **minus** cᵢⱼ times the divided remainder
of f at Z about z₀, positive. Thus

    cᵢⱼ (δᵢⱼ(x)−δᵢⱼ(H))
      ≤ cᵢⱼ cot(δᵢⱼ(H)) (Δᵢ+Δⱼ) − Cᵢⱼ (Δᵢ+Δⱼ)².              (6)

The case of zero turn follows by continuity. Set Cᵢⱼ = 0 for
the six pairs. All evaluations of g use atanh(1−2x).

### One matrix

Sum (6), and then use (4). The linear term becomes −Σ λᵢuᵢ
by definition. For each pair ij, (3) and

    0 ≤ uᵢ+uⱼ ≤ mᵢⱼ−1+D

allow us to bound λᵢ(uᵢ+uⱼ) below by
λᵢ(uᵢ+uⱼ)²/(mᵢⱼ−1+D). Each denominator is positive.

For additional contacts take η = 1/20 in pattern 48 and 1/10
in 63. By (5) and the elementary two-term square estimate,

    (Δᵢ+Δⱼ)² ≥ (1−η)(aᵢuᵢ+aⱼuⱼ)²
                 − 2(1/η−1)(bᵢ²uᵢ²+bⱼ²uⱼ²) = Lᵢⱼ(u).

We have therefore proved

    F(H) − F(x) ≥ Σ_pairs λᵢ(uᵢ+uⱼ)²/(mᵢⱼ−1+D)
                  + Σ_contacts Cᵢⱼ Lᵢⱼ(u) − Σᵢ dᵢ Kᵢ uᵢ².     (7)

The right side is **positive definite** in the twelve variables.
[The checker](six_turns.py) encloses each coefficient, takes
the lower endpoints of the matrix and subtracts the sum of
interval widths in each row from its diagonal. The difference
from the actual matrix is positive semidefinite by symmetric
diagonal dominance. After scaling, all pivots of this lower
matrix are positive by integer arithmetic.

By (2), F(H) = (A+B)π. Combine (7) with (1). Necessarily
x = H. The normals must all have squared height D, impossible
for 63 since D > U. For 48 this is impossible when all normals
are strictly below D₆. This proves the theorem's lower bound.

## 5. Realising equality

Use pattern 48 with the exact solution of §3. Give the twelve
rays positive square roots of their Hᵢ as vertical coordinates.
Go along wxyz with azimuth increments π+δ, then lay out P,Q
using π−δ and R using π+δ. Equations (2) give consistency
modulo 2π at the far endpoints. The turn formula gives exactly
the required perpendicularities. The checker carries out these
rotations by their sines and cosines and verifies that the
eighteen rays after adding the six normals are distinct, with
no further edges and exactly six geometric triples.

The pairs cannot be met independently. Choosing 1 rules out
4 and 8, forcing 5 and 9. These rule out both 2 and 3. Choosing
0 forces 3 and 7, and 3 forces 8. Now 7 and 8 rule out a and b.
Since the normals all have squared height D₆, every higher
cutoff fails. In fact (1) at equality forces both longer
odd paths P,Q and the path R to have all their turns aligned
as in the construction. All three comparisons use endpoint
differences strictly between zero and π. This also fixes the
arrangement up to rotations, reflection and relabelling for
the obstruction at the sharp cutoff.

For the cap assertion, any set of choices in a closed cap of
squared sine strictly less than D₆ is independent and can only
block rays below squared height D₆. Thus at least seven bases
must miss it in an uncolourable family. Conversely mark the
projection of the pole onto each pair's plane in the equality
example. Each mark has squared height 1−D₆ and blocks its normal.
Apply the closed-cap construction of
[099b](../local-forcing/099b-sharp-angles-in-critical-systems.md)
to force all the marks and pass to a ray-critical subset.
Every added basis is met. There are at most six misses, and
at least six by 088h. This construction makes no small-order claim.

## Replay

From this directory use Python 3.10+ with assertions enabled
and a C++20 compiler supporting unsigned 128-bit integers.

    TMPDIR="$HOME/tmp" python3 -B six_threshold.py

The [verifier](six_threshold.py) uses the generators of 088i
and 027g, the [integer forms](six_threshold.txt.xz) and
the two small root boxes of §3. It checks 1,178 ordinary leaf
forms, 83 bounds on the two special patterns and 493 assignments
after a force. The forced-chain certificates at 53/500 can be
replayed with `python3 -B five_cap.py` as in 088h.

In the special patterns the keys l,u give lower and upper
bounds on one height, p bounds a pair sum above, e bounds
a contact sum below, w excludes a same-side possibility, and
o checks the order in 63. Key F names a five-context pattern
and a bit per pair, with a one for a normal excluded by Z.
