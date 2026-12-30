# Seven bases cannot cover a 45° cap

**Theorem, computer-assisted.** For any real ray v in dimension three
and any seven orthogonal triples, there is a unit vector u with

    |u · v|² > 1/2,       max_{b in B} |u · b|² > 1/2 for each triple B.

Use unit representatives throughout. The triples can be positioned
freely and can share rays. Equivalently, the seven closed gaps

    D(B) = {u on the sphere with |u · b|² ≤ 1/2 for every b in B}

cannot cover the open 45° cap around v. A finite union of these gaps
covers the open cap if and only if it covers the closed one.

**Consequence.** Forcing a ray to zero needs **at least eight bases
missing that ray**. In an uncolourable family of T required triples
every ray belongs to at most T−8 of them, including when some
orthogonal triples are not required. Indeed, assigning 1 precisely to
rays with |u · b|² > 1/2 forbids two perpendicular ones. Every triple
through v is automatically met. Fewer than seven triples can be padded
by repetitions. The theorem leaves the eight-base cap question open.

This improves seven in [round 32](../../notebook/32-forcing-a-zero.md)
and subsumes the special case in [025](025-affine-cap-test.md).
It does not rely on the computational 20-ray bound, the enumeration of
graphs, or the realisability of any particular incidence pattern.
The proof below reduces all seven orientations to a check on the
two-dimensional simplex of squared heights for **one** base.
For formalisation see the [finite counting proof](lean-handoff.md)
and the [shorter certificate](025d-shorter-certificate.md).
[025c](025c-angular-separation.md) gives a uniform margin, smaller
cap bounds, and angle constraints on pairs of shared rays.

## Comparing two circles

Let azimuth be measured on a circle of circumference W, with ordinary
length |·|. Two concentric circles on the cap have the same azimuth
coordinate, even though their spherical circumferences differ. A basis
contributes a union of angular intervals on each circle. A necessary
condition for coverage is that these lengths sum to at least W on
each circle. This alone misses a geometric obstruction. Suppose one
broad interval disappears on going from the first circle to the second.
The other bases have to enter it. If their intervals hardly move,
much of the original interval was already covered twice.

The following lemma quantifies this observation. It uses no geometry
of bases. All sets may be taken to be finite unions of intervals,
ignoring endpoints of measure zero.

**Transport lemma.** Let (Hᵢ) and (Kᵢ) be two covers of the azimuth
circle, with the same finite index set. Fix d ≥ 0 and λ ≥ 1. For
each i make the following choices.

* Discard length Pᵢ from Kᵢ.
* Map the remainder into Hᵢ with displacement at most d, so that
  the preimage of any set of length t has length at most λt.
* Choose Eᵢ in Hᵢ such that the whole closed d-neighbourhood of
  each point of Eᵢ is inside Hᵢ and misses the image of the map.

Then

    Σᵢ ( |Hᵢ| + (Pᵢ − |Eᵢ|)/λ ) ≥ W.                         (1)

**Proof.** Write h for the multiplicity of the first cover, e for
the multiplicity of the Eᵢ, and m for the multiplicity of the map
images. Let L be the union of the Eᵢ and U the union of the closed d-balls
centred at points of L.
At y in U at least one of the h(y) old intervals, counted by index,
cannot supply an image. At y in L at least e(y) of them cannot.
Consequently

    ∫_U m ≤ ∫_U (h−1) − ∫_L (e−1)
          ≤ Σᵢ |Hᵢ| − W − (Σᵢ |Eᵢ| − |L|),

where h ≥ 1 everywhere. On the second circle, L is covered by
the Kᵢ. Every point in L that was not discarded by a covering Kᵢ
maps into U. Thus |L| ≤ Σᵢ Pᵢ + λ ∫_U m. Combine the two inequalities
and use (λ−1)|L| ≤ (λ−1)Σᵢ |Eᵢ| to obtain (1). ∎

In applying the lemma, the sets Hᵢ and Kᵢ may independently be
**supersets** of the true gaps at the two latitudes. Each map, and
each enlargement, may be chosen using that base alone. Rotating or
reflecting both sets and the map together preserves every quantity
in (1). Therefore the absolute azimuth of a base and the choice of
clockwise order are immaterial.

For example, consider H = [0,10] and K = [0,4], with d=1 and λ=2.
The linear map to [0,3] moves points by at most one. The unused
part of H has length seven and, after trimming one unit at either end,
gives E of length five. This base contributes just 7.5 to (1).

## How to verify a row of the certificate

Each row of [transport-weights.txt](transport-weights.txt) is either
a single circle or a pair with a transport test (1). In each case
a cover has total contribution at least W. We compute an upper bound
for the contribution of one base, using only its three squared heights
xᵢ = |bᵢ · v|², ordered x₀ ≥ x₁ ≥ x₂, with sum one. If a base contains
v it has empty gap on the open cap and can be dropped, so suppose
x₀ < 1. Take the representatives bᵢ with nonnegative vertical coordinate.

At polar radius r in (0,π/4] about v, each ray cuts out an open arc.
The scalar product with u is

    √xᵢ cos r + √(1−xᵢ) sin r cos(θ−zᵢ),

where zᵢ is the azimuth of the horizontal projection. The product
is never below −1/√2. The excluded arc has half width

    α(r,x) = arccos clip((1/√2 − √x cos r)/(√(1−x) sin r)),

clipping to [−1,1]. It is nondecreasing in x as in 025. The excluded
arcs have disjoint interiors by Pythagoras. Thus a single-circle
contribution is W minus twice the sum of the three half widths,
in the chosen angular units.

For two circles we need the centres as well. Choose z₀ = 0. For
distinct i,j,k, the angle Δᵢⱼ of the two projections satisfies

    cos Δᵢⱼ = −√(xᵢ xⱼ / (xᵢ xⱼ + xₖ)).

Indeed their inner product before normalisation is −√(xᵢ xⱼ), and
(1−xᵢ)(1−xⱼ) = xᵢ xⱼ + xₖ. All three separations are at least
π/2. Up to reflection, the next centres are z₁=Δ₀₁ and z₂=W−Δ₀₂.
The same formulas apply if one height is zero, with the first two
projections then opposite.

### Enlarging gaps and matching intervals

On each cell of the simplex the checker uses lower bounds on the
half widths. For paired circles it also uses intervals for the
centres. It fixes a centre at an integer midpoint and further reduces
the half width by the maximum error in that centre, stopping at zero.
This retains a subset of the true excluded arc, hence enlarges the
gap. The following construction gives an explicit choice in (1).

1. Retain the first n excluded arcs in the second circle, and only
   the first m in the first, for each 1 ≤ m ≤ n ≤ 3. Replace the
   remaining half widths by zero. A zero width is just an artificial
   cut through the gap. Unwrap the circle at the first centre,
   beginning with [α₀,W−α₀]. Cut out the next n−1 open arcs in order,
   clipping their endpoints to that interval. The other half widths
   are at most a quarter of W and their centres are at least a
   quarter-turn from the origin. This gives n intervals in each gap,
   allowing intervals of length zero.
2. Pair corresponding intervals in order. Write I=[a,b] in H,
   J=[c,e] in K. Set x=max(c,a−d), y=min(e,b+d),
   m'=max(0,min(y−x,⌊λ(b−a)⌋)). If m'=0 discard J. Otherwise map
   [x,x+m'] linearly onto [p,q], where

       p = max(a,x−d),      q = max(p+⌈m'/λ⌉, x+m'−d).

   Alternatively reflect the construction to map the last m' units
   ending at y. Discard the rest of J. The checker verifies for **both**
   choices that the image is in I, the endpoint displacements are at
   most d, and m' ≤ λ(q−p) using the respective endpoints. Thus the
   whole linear map has the displacement and preimage bounds required
   by the lemma. Images in different paired intervals have disjoint
   interiors. Discarded endpoints make no contribution to length.
3. The intervals left unused on the two ends of I have known lengths.
   For a fully unused I allocate its whole length to one end or the
   other. Where consecutive old intervals meet, join the touching
   unused pieces. From each resulting length t take max(0,t−2d) for
   E, removing d at both ends. Use open interiors to keep the image
   and its endpoints disjoint from the required neighbourhood, up
   to null sets. The checker keeps the largest total over left and
   right choices by a two-state recurrence. For each choice on the
   next interval, add the trimmed contribution at the intervening
   cut to each previous value and retain the larger. At the two
   outer ends trim separately.
4. Round the contribution in (1) **up** to an integer. Retain the
   smallest value over the six pairs (m,n). The trivial bound W is
   always available by using both full circles and the identity map.

## The finite check

Run in this directory with a C++17 compiler supporting signed
128-bit integers, with assertions enabled.

    g++ -std=c++17 -O3 transport.cpp -o /tmp/ks-transport
    /tmp/ks-transport < transport-weights.txt

The [checker](transport.cpp) uses M = 2²⁰, W = 2M, angular unit π/M.
The columns of each certificate row are

| Column | Meaning |
|---|---|
| r | first polar radius, rounded to the nearest angular unit from r/2 degrees |
| s | second radius in the same convention, or zero for a single circle |
| d | displacement bound rounded to the nearest angular unit from d/10 degrees |
| l | density bound λ = l/20 for paired circles |
| w | positive integer weight |

These rounded angles **define** the test. The 55 weights add to 703488960.
The checker proves that for every point of the simplex the weighted
sum of the upper bounds for one base is at most 210760466198516.
For a seven-base cover summing the lower bounds W across the same
rows would require

    7 · 210760466198516 ≥ 703488960 · 2097152 = 1475323279441920.

In fact the left side is 1475323263389612. This contradiction proves
the theorem.

### Subdivision and rounding

The initial cube [0,N]³, N = 2²⁵, is intersected with the plane where
the three coordinates add to N. Divide coordinates by N to get the
squared heights. Every cell is a cube of side h whose lower coordinates
sum to either N−h or N−2h. Bisecting the three axes gives four children
with a two-dimensional intersection with the plane. In the first case
take zero or one upper half, and in the second take two or three upper
halves. Their closed triangles include all boundaries. Keep only the
ordered lower corners. An ordered point on a subdivision boundary
can always be assigned to such a child, choosing the earlier coordinate
first in a tie.

For each cell take the three lower coordinates to bound the half
widths, using monotonicity. For Δᵢⱼ, its negative cosine increases
with xᵢ xⱼ and decreases with xₖ, so two corners of the box suffice
for its bounds. A zero denominator uses the trivial endpoint π/2
or π. All cosine values at the angular grid points are enclosed
by integer half-angle square roots with reflection about π/2.
The denominator is 10¹¹. The only floating-point operation used
to estimate a square root is followed by adjustment and the exact
integer test q² ≤ t < (q+1)². The fixed-point products and the
final integer comparison fit in the types indicated in the code.

If the weighted sum is small enough, accept the entire triangle.
Otherwise subdivide. The run visited 966080 nodes, accepting
724217 leaves with maximum depth 18. The check is independent
of how the weights were found.

### Discovery and scope

The search used a linear program with nonnegative weights on the
circle and transport inequalities. Each sampled triple of squared
heights supplies one constraint. Repeatedly adding adverse positions
and new pairs of radii gave the table above. No floating-point
optimisation is needed to verify it. This is a finite computer-assisted
proof, pending independent checking and formalisation. It establishes
a local obstruction to forcing. It gives no new total ray bound on its
own.
