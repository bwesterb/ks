# The field of squared cosines from one island

Take X, S and the missed basis F as in
[064](064-one-failure-generators.md). Assume also that S has
unit representatives with **all mutual dot products positive**.
This holds on an island, by orienting towards its pole. Let

    c(x,y) = (x·y)² / ((x·x)(y·y)),
    L = ℚ(c(x,y) for x,y in S),
    K = ℚ(c(x,y) for x,y in X).

**Theorem.** Through thirty rays, **[K:L] ≤ 2** for every
such S. If S generates X by common perpendiculars then **K = L**.
This includes the case where some axis of F has two blockers.

In the only remaining case take the three unique blockers u,v,w
in S of the three axes of F, in order. With p = c(u,v),
q = c(u,w), r = c(v,w),

    K = L(√D),          D = (1−p−q−r)² − 4pqr ≥ 0.               (1)

Equation (1) holds whenever all three blockers are unique,
including when S generates X. Thus in this last situation D
must be a square in L. All these statements are about the
given placement. There is no rigidity assumption.

The only order-dependent part is the generation theorem 064.
At any order, if S together with F generates, the conclusions
hold. For example the [checks in 064](064-one-failure-generators.md#4-checks-beyond-the-order-bound)
give equality K = L for every island of Conway–Kochen 31 and
Peres 33. In particular every Peres island exhibits an irrational
squared cosine within its own selection, since the full field
is ℚ(√2) by [049e](../fields/049e-one-row.md).

## 1. Recovering a metric and the selected rays from L

Use a basis of three vectors, not necessarily orthogonal, in
which the matrix of the inner product has entries in L. A ray
is known over L in this basis when it has a nonzero representative
with entries in L. Common perpendiculars of two known rays are
then known by two linear equations. All squared cosines among
known rays belong to L.

### At least one axis has a single blocker

By 064 §2 there are three different unit representatives
s,a,b in S with a·b = (a·s)(s·b). Use as coordinate basis

    s,       A = a/(s·a)−s,       B = b/(s·b)−s.

They are orthogonal with squared norms 1, α, β, where
α = 1/c(s,a)−1 and β = 1/c(s,b)−1. For a selected ray take
the representative t with s·t = 1. Then

    t = s + xA + yB,      U = 1+αx,       V = 1+βy.

Its squared norm m = 1/c(s,t) is known. Also U,V are positive
and U² = m(1+α)c(a,t), V² = m(1+β)c(b,t) are known.
The norm equation

    m−1 = (U−1)²/α + (V−1)²/β

gives U/α + V/β in L. This sum is positive, so dividing the
difference of their known squares by it gives U/α − V/β as
well. Both x,y are in L. This proves the assertion even for
selected rays other than the three in the product.

### Each axis has at least two blockers

Take F as orthonormal frame. Let Hᵢ be its plane with coordinate
i zero. Every Hᵢ contains selected rays, each with two nonzero
coordinates. Orient S as in the hypothesis. Across two planes
the dot product is just a product in their common position.
Consequently by changing signs of the axes we can make **both
nonzero coordinates positive on every selected plane ray**.

There must be at least one selected interior ray t, meaning all
its coordinates are nonzero. Otherwise all bases avoiding F
are side bases, with one selected plane ray and two interiors.
Here and below avoiding F means disjoint from F. Indeed no
basis avoiding F can contain two plane rays. We would get the
following colouring, a special case of
[056 §3](../base-types/056-six-after-deleting-a-basis.md).

* Select axis 1 and every interior ray of sign pattern (+,−,+)
  up to simultaneous reversal.
* Select no non-axis ray in H₁. In H₂ and H₃ select exactly
  the non-axis rays whose two nonzero signs agree up to
  reversal with the indicated pattern in those positions.

This is independent. Within a plane two perpendicular non-axis
rays have opposite coordinate-product signs, and plane rays
across planes cannot be perpendicular. Selected interiors are
compatible with the selected plane rays by their two signs.
Each basis meeting F is hit. In a side basis with plane normal
in Hᵢ, the two interiors have opposite signs in the two
positions other than i, since that normal has positive entries
there. They realise the two possible sign patterns with this
property, as they are perpendicular. For i = 1,3 one interior
is selected. For i = 2 the plane normal is selected. This
contradiction proves the claim about t.

For unit blockers u in H₁, v in H₂, w in H₃ put

    Uᵤ = u₃²,       Vᵥ = v₃²,       W_w = w₂².

Then

    c(u,v) = Uᵤ Vᵥ,                   c(u,w) = (1−Uᵤ) W_w,
    c(v,w) = (1−Vᵥ)(1−W_w).                                  (2)

For two different u,u′ the values Uᵤ,Uᵤ′ differ by positivity
and distinctness. The ratios Uᵤ/Uᵤ′ and (1−Uᵤ)/(1−Uᵤ′) are in L
by (2). The two linear equations give Uᵤ,Uᵤ′ in L, and hence
every U,V,W by (2).

Choose representatives

    (0,a,1), (0,a′,1) in H₁,       (b,0,1), (b′,0,1) in H₂.

Their slopes are positive with squares in L. The products aa′
and bb′ belong to L by expanding the squared cosines within
each plane. Use the scaled frame with axis lengths b,a,1.
Its metric has entries in L.

For any unit ray (x,y,z) in S we know (ay+z)² and (a′y+z)²
from its squared cosines with these blockers. Dividing by a
and a′, subtracting and dividing by 1/a−1/a′ gives

    z² − aa′ y² in L.

Indeed the two coefficients multiplying the known squares
are a′/(a′−a) and −a/(a′−a), both in L. Likewise z²−bb′x²
is in L. Together with x²+y²+z² = 1 these give all three
squares, since aa′,bb′ are positive. Expanding once more gives
ayz,bxz in L. For z nonzero this yields x/(bz), y/(az)
in L as required.

Finally a selected ray with z = 0 has form (d,1,0) with d²
known. Apply its squared cosine to the selected interior t
proved to exist, writing t = (x,y,z). This gives dxy in L.
The remaining ratio in the scaled frame is

    da/b = (dxy)(ayz) / ((bxz)y²) in L.

So the selected rays are known over L in this case too.

## 2. Solving for the missed basis

If S generates all of X, §1 gives K = L. In particular this
works as soon as one axis has two blockers. It remains to
treat the three unique blockers, with the same signs as before
in the actual orthonormal frame F. Let U,V,W be the three
squares from (2). We have

    p = UV,       q = (1−U)W,       r = (1−V)(1−W).

Eliminating V,W gives

    (1−r)U² − (1+p−q−r)U + p(1−q) = 0.

Its discriminant is exactly D in (1). Thus L(U) = L(√D)
and this field is contained in K because U is an actual
squared cosine with the third axis.

For the other inclusion, use the metric and representatives
from §1. The three blockers u,v,w are linearly independent.
In the frame F their determinant has two nonzero terms of
the same sign. The orthogonal projection h of u onto axis 3
is therefore given uniquely by

    h·u = U(u·u),       h·v = u·v,       h·w = 0.

These equations hold for arbitrary representative lengths.
They are linear over L(U). Thus we know axis 3 over L(U),
and 064 recovers all of X. This proves (1).

In particular, given the placement of S and the incidences,
there are at most two completions. A second root has to
survive **all** the remaining perpendicularities. The
discriminant alone does not assert that two completions exist.
