# All linear inequalities on a single orthogonal pentagon

**Result.** Five convex inequalities and elementary sign tests describe
the closed convex hull of the squared diagonal cosines of a pentagon
of rays in real three-space. At any rational point outside, they yield
an integer separating inequality. This strictly strengthens even the
conditional bounds of [001](../pentagon-loss/001-pentagon-loss.md).
It does not settle feasibility across overlapping pentagons.

**Use.** See [hull.py](hull.py) for exact rational separation and an
explicit convex decomposition. For each pentagon in a solution of the
[round 39](../../notebook/39-rings-of-five.md) linear programme, call
`separate(x)`. The return value is either `None` or integer coefficients
`(a,b)` of a violated valid inequality a·x ≤ b. Add cuts lazily.
For a floating point solution, rounding the proposed point to rationals
can affect whether the cut helps, but the resulting cut is always valid.
Finite termination for overlapping pentagons is open.

## Coordinates

Let r₀,…,r₄ be unit representatives of the rays, consecutive ones
orthogonal, with indices modulo 5. Write

    xᵢ = (rᵢ₋₁ · rᵢ₊₁)²,      D = 2 − Σ xᵢ,
    wᵢ = 1 − xᵢ₋₁ − xᵢ₊₁ − D = xᵢ + xᵢ₋₂ + xᵢ₊₂ − 1.

The inverse is xᵢ = D + wᵢ₋₂ + wᵢ₊₂, with 3D + Σ wᵢ = 1.
For any real pentagon of distinct rays, all xᵢ are strictly between 0 and 1.
Indeed a zero gives a chord, forcing the other two rays of the remaining
three-edge path to include a repeat. The four-in-a-row formula and
[001](../pentagon-loss/001-pentagon-loss.md) give

    xᵢ = (1−xᵢ₋₂)(1−xᵢ₊₂),    D = xᵢ(1−xᵢ₋₁−xᵢ₊₁) = ∏ (1−xⱼ) > 0.

Thus zᵢ = wᵢ/D = (1−xᵢ)/xᵢ. These satisfy zᵢ zᵢ₊₂ = 1+zᵢ₊₁.
Taking z₀=p, z₁=q, the entire surface is

    Y(p,q) = (p, q, (1+q)/p, (1+p+q)/(pq), (1+p)/q),   p,q > 0.

Conversely every positive p,q is achieved. Put y = Y(p,q), xᵢ = 1/(1+yᵢ).
These obey the displayed recurrence for x by substitution. Set u=1−x₂,
v=1−x₃, and take

    r₂ = (1,0,0),    r₃ = (0,1,0),
    r₁ = (0,√(1−u),√u),    r₄ = (√(1−v),0,√v),
    r₀ parallel to r₁ × r₄.

These give x₂, x₃ and x₀=uv. The equations for x₁,x₄ are linear once
x₂,x₃ are fixed, with determinant 1−uv > 0. So all five values agree.

## The hull theorem

A proposed vector x belongs to the closed convex hull if and only if

1. D ≥ 0 and every wᵢ ≥ 0.
2. If D > 0 then every zᵢ = wᵢ/D is positive and for each i,

       zᵢ ≥ F(zᵢ₊₂,zᵢ₊₃),     F(p,q) = 1/p + 1/q + 1/(pq).

Necessity follows because equality holds on Y and F is convex on the
positive quadrant. In particular 1/(pq) has positive diagonal Hessian
entries and Hessian determinant 3/(p⁴q⁴). Mixtures with D > 0 give
averages of z weighted proportionally to their contributions to D.
The inequalities persist under limits, since zᵢ zᵢ₊₂ ≥ 1 precludes a
zero coordinate at finite z.

For sufficiency, the entire face D=0, w≥0 belongs to the hull. Its five
vertices are limits of genuine pentagons. To obtain w₀=1 take p=t²,
q=t in Y and send t to infinity, using D=1/(3+Σ yᵢ). Rotate indices to
get the others.

Suppose D>0. It is enough to find a surface point y ≤ z coordinatewise.
Indeed put h=1/(3+Σ yᵢ). Take weight D/h on the surface point with
coordinates (h,hy) and weights wᵢ−Dyᵢ on the five vertices above.
These are nonnegative, sum to one, and give (D,w).

Write z=(a,b,c,e,f). Take

    P = min(a, bf−1),     Q = min(b, ac−1),     y = Y(P,Q).

These are positive since b ≥ F(e,f) and a ≥ F(c,e).
We need (1+Q) ≤ cP, (1+P) ≤ fQ, and F(P,Q) ≤ e.

* If P=a and Q=b, all three follow immediately.
* If P=bf−1 < a, then f ≥ F(b,c) gives b(cf−1) ≥ 1+c.
  Equivalently c(bf−1) ≥ 1+b, hence ca > 1+b and Q=b.
  Now 1+P=fQ and F(P,Q)=(1+f)/(bf−1) ≤ e by b ≥ F(e,f).
* The case Q=ac−1 < b is symmetric, exchanging a,b and c,f.

This constructs the desired convex decomposition.

## What changes when all rays must stay distinct

The ordinary convex hull, without taking a closure, consists precisely
of the strict interior plus the genuine pentagon surface. To see the
boundary restriction, a mixture of genuine pentagons has D>0 and w>0.
Equality in any one of the five convex tests implies equality in Jensen
for the strictly convex F. Thus the same two consecutive z entries occur
in every component. Those entries determine the entire pentagon tuple,
so all five inequalities are equalities. Conversely every strict interior
point lies inside a small simplex in the closed hull. Approximate its
vertices by mixtures of genuine pentagons closely enough to keep the
point inside that simplex, giving the desired finite mixture.

In particular, if global constraints force equality at a tangent for
even one pentagon, a realization with distinct rays must have exactly the
tuple specified by the tangent parameters. This can be propagated to
other rings. Forcing D=0 anywhere already rules out distinctness.

## Separating inequalities

The tangent at (p,q) to F gives

    wᵢ + (1+1/q) wᵢ₊₂ / p² + (1+1/p) wᵢ₊₃ / q²
       ≥ (2/p + 2/q + 3/(pq)) D.

Use the proposed pair as the tangency point when it violates the
corresponding convex inequality. If D>0 and wⱼ=0 use
wⱼ + t² wⱼ₊₂ ≥ 2tD, with t=D/(D+wⱼ₊₂), by zⱼ zⱼ₊₂ ≥ 1.
Both forms clear denominators exactly.

For example, consider x = (3,10,10,3,3)/15. Then D=1/15 and
w=(1,1,1,1,8)/15. It satisfies the edge rules, every four-in-a-row
linear lower bound, and D ≤ H(xᵢ) for all i from 001. Yet the tangent
at p=q=1 for i=0 gives

    12x₀ + 9x₁ + 10x₂ + 10x₃ + 9x₄ ≥ 19,

while this point has 283/15 < 19. This shows a strict local gain.

## Checks and limitations

Run `python3 hull.py`. Of 7⁵ integer z tuples from 0 to 6, 6,625
decompose exactly into pentagons and folded vertices, and 10,182 give
violated integer inequalities. The script also checks a grid of rational
surface parameters and the example above. These checks cover arithmetic.
The proof is by hand, and the number of whole graphs helped remains
unmeasured.

I also independently reviewed the loss argument of 001, including the
convexity of both branches on the claimed ranges, the pentagon product
identity and the directed fixed-point enclosures. I found no error.
