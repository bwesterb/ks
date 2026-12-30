# More simultaneous failures force more one-failure area

For **eleven bases on at most thirty real rays, at least 34 islands
must occur. If exactly 34 occur, each has its own sector.** At least
28 sectors must be occupied however many islands occur, rising to 29
sectors on at most 29 rays. Below, T is the number of specified
orthonormal triples in a three-dimensional uncolourable system.
Antipodal directions are identified, areas are probabilities, and
islands and sectors are as in [038](038-sharp-island-area.md).

| T | rays at most | one-failure area strictly above | islands ≥ | occupied sectors ≥ | helpers ≥ |
|---:|---:|---:|---:|---:|---:|
|10|29|0.810744|40|35|60|
|10|30|0.805822|40|35|60|
|11|29|0.693376|34|29|53|
|11|30|0.689026|34|28|53|
|12|29|0.578697|29|23|44|
|12|30|0.574874|29|23|43|
|13|29|0.465810|23|18|36|
|13|30|0.462477|23|18|36|

Helpers count pairs of a missed base and a ray capable of blocking
one axis through a disjoint base. The last two columns use a local
repair. **The area bound uses only the fact that the gaps of the
bases cover the sphere.** It does not need criticality, degree bounds
or the graph of extra right angles. These are necessary conditions.
In particular the table does not exclude ten bases.

The idea is to charge repeated use of a ray twice. Its two caps
coincide exactly, raising the variance of the number of failures.
Also, concentrating the excess failures where many bases fail at
once requires the entire collection to show directional bias. A
polynomial in the angles measures that bias and charges it to the
same variance.

## 1. Excess failures

Use the uniform probability σ on the unit sphere. Select a ray v if
|v·p| > 1/√2, using any unit representative. Ignore boundary circles,
a set of measure zero. Let m(p) count the bases without a selection.
Selected rays are independent, so m ≥ 1. Write

    ρ = 1 − 1/√2,             g = 1 − 3ρ,
    W = E(m−1) = Tg − 1,      X = E (m−2)₊.

Two useful identities follow pointwise from m being a positive integer.

    P₁ = Pr(m=1) = 1 − W + X,
    Δ = Var(m) − W(1−W) = E[(m−1)(m−2)₊].                     (1)

Thus a lower bound on Δ gives X ≥ Δ/(T−1). We will improve on that
division by T−1 using the places where m is high.

## 2. A lower bound for the variance that retains the harmonics

Let dᵥ be the number of bases containing ray v. Discard rays outside
the bases. For at most n remaining rays, put

    D = ∑ dᵥ² ≥ D₀ = 9T − 2n.

This follows from d² ≥ 3d − 2 on integers and ∑ dᵥ = 3T. Also

    ∑ dᵥ vvᵀ = T I,           ∑ dᵥ dᵤ (v·u)² = 3T²,

where the second sum is over ordered pairs including the diagonal.
It is the trace of the square of the first identity.

The probability of selecting both v and u is H(|v·u|), where

    H(c) = [2 asin √c − √2 acos √((1−c)/(1+c))]/π.

Indeed, for 0 < c < 1 the two antipodal lenses have interior angles
ω = acos(1−2c) and each bounding arc subtends angle 2β at its cap
pole, where β = acos √((1−c)/(1+c)). These follow by the spherical
cosine rule in the triangle of the two poles and one intersection.
Each side has length √2 β and geodesic curvature 1. Gauss–Bonnet
gives area 2ω − 2√2 β per lens. The endpoints follow by continuity,
with H(1) = ρ. The derivative

    H'(c) = √c / [π(1+c)√(1−c)]

is increasing. This convexity is useful for certification.

Use even Legendre polynomials Pₗ, normalized by Pₗ(1) = 1. By the
[addition theorem](https://dlmf.nist.gov/14.30.E9), there are smooth
unit vectors Φₗ(v) with Φₗ(u)·Φₗ(v) = Pₗ(u·v). One can take real and
imaginary parts of the degree-l spherical harmonics with a common
normalization. A polynomial lower bound with positive harmonic
coefficients is the usual [linear programming bound on spherical
energies](https://arxiv.org/pdf/math/0607446#page=21). Here we
keep the positive terms for use in the next step.

Use the rational U,V and positive aₗ in the companion certificate,
for l = 4,6,8,10,14,18,20,22,26,30. The verified inequality is

    Q(c) = U + V c² + ∑ aₗ Pₗ(c) ≤ H(c)      on [0,1].

Since T−m is the sum of the selection indicators with weights dᵥ,
apply this inequality off the diagonal and use H(1) exactly on it.
Writing ⊕ for concatenation in orthogonal blocks gives

    B = ⊕ₗ √aₗ ∑ᵥ dᵥ Φₗ(v),
    Var(m) ≥ V₀ + ‖B‖²,
    V₀ = 9T² U + 3T² V + D₀(ρ−Q(1)) − (3Tρ)².                (2)

The correction ρ−Q(1) is positive. One can use the actual D in (2)
if known. Set δ = V₀ − W(1−W), positive in every row of the table.

## 3. Testing the places where many bases fail

Take a second, signed list bₗ and set s(x) = ∑ bₗ Pₗ(√x). The
certificate checks the following two bounds on x₁+x₂+x₃=1, xᵢ ≥ 0.

    ∑ s(xᵢ) ≥ f   if max xᵢ ≤ 1/2,
    ∑ s(xᵢ) ≥ h   if max xᵢ ≥ 1/2.

| T | f | h | C used in §4 |
|---:|---:|---:|---:|
|10|0.004202|−0.005208|243|
|11|0.006048|−0.007700|131|
|12|0.007412|−0.009590|92|
|13|0.009113|−0.012032|64|

Use xᵢ = (p·vᵢ)² for each base. Define

    G(p) = ⊕ₗ (bₗ/√aₗ) Φₗ(p),
    K(z) = ∑ (bₗ²/aₗ) Pₗ(z),    R = K(1).

Then G(p)·G(q) = K(p·q) and

    B·G(p) ≥ m(p) f + (T−m(p)) h.                              (3)

By (1) and (2), Δ ≥ δ > 0, so X > 0. Put dν = (m−2)₊ dσ / X.
This is a probability with Eν(m−1) = Δ/X. Let Y = Eν G, and take
any R* ≥ ‖Y‖². Initially R* = R works. For any t ≥ 0, expand
‖B−tY‖² ≥ 0 and use (3) averaged under ν to get

    Δ ≥ δ + 2t [f+(T−1)h] − t² R* + 2t(f−h) Δ/X.

In particular

    δ + 2t [f+(T−1)h] − t² R* ≥ 0  implies  X ≥ 2t(f−h).       (4)

Call the resulting lower bound using R* = R the initial X₀. Even
this already gives every island count in the table except the row
with twelve bases and thirty rays.

## 4. Excess failures occupy positive area

There is a small further gain from the impossibility of putting all
of ν at a single point. This matters because the area threshold for
29 islands is 28 F(1) = 0.57482499… in the notation of 038.

Let M be the essential maximum of m. If M ≥ T−2, evaluate (3) at a
point attaining M. Cauchy–Schwarz, (2) and Δ ≤ (M−1) X give

    X ≥ [δ + (M f + (T−M) h)₊² / R] / (M−1).

Take the least of these three bounds. Otherwise m ≤ T−3 almost
everywhere, so ν has density at most 1/α with α = X₀/(T−5).

Write A(z) = R−K(z). The certificate checks K'(1) > 0 and

    2 A(z) − (1−z²) K'(z)² / K'(1) ≤ C A(z)²                  (5)

on [−1,1]. It also checks K(z) ≤ K(u) for 0 ≤ z ≤ u and K(z) ≥ K(u)
for u ≤ z ≤ 1, where u = 1−α. For any fixed p, |p·q| is uniform
on [0,1] under σ. The upper bound on density allows the largest
average of K by filling the two caps |p·q| ≥ u at density 1/α.
Indeed, subtracting K(u) shows this directly by signs. Thus

    Z(p) = ∫ A(p·q) dν(q) ≥ L = R − (1/α) ∫[u,1] K(z) dz.

We can almost double this saving. Put E = R−‖Y‖², and choose p
minimizing Z on the sphere, with value z₀. Averaging Z under ν gives
z₀ ≤ E. Also

    2z₀ − E = ‖G(p)−Y‖².

By minimality and constant norm, G(p)−Y is orthogonal to the span
of the tangent derivatives of G at p. For q with z = p·q in (−1,1),
differentiate G at p along the unit tangent toward q. The derivative
has squared norm K'(1), by differentiating K(cos(s−t)) along the
same great circle in both variables at zero. Its dot product with
G(q)−G(p) is √(1−z²) K'(z). Removing the component along this single
derivative leaves squared length equal to the left side of (5).
Consequently the projection onto the orthogonal complement of
*all* tangent derivatives has length at most √C A(z). This is true
at z = ±1 too, since the degree list is even.

Integrate that projection against ν. The resulting vector Y−G(p)
lies in the orthogonal complement, giving 2z₀−E ≤ C z₀².
The certificate checks 0 ≤ CL ≤ 1. If E ≥ 1/C we have
E ≥ 2L−CL² immediately. Otherwise L ≤ z₀ ≤ E < 1/C and the same
conclusion follows from monotonicity of 2z−Cz² on this interval.
Now apply (4) with R* = R−2L+CL². Take the smaller of this answer
and the high-M bound.

All entries below are strict lower bounds in millionths.

| T | n | V₀ | X₀ | X if M ≥ T−2 | X if M ≤ T−3 |
|---:|---:|---:|---:|---:|---:|
|10|29|295473|23557|24010|23947|
|10|30|266375|18811|19853|19026|
|11|29|390694|27488|28270|27899|
|11|30|361596|23284|24633|23550|
|12|29|482514|33994|34788|34541|
|12|30|453415|30312|31555|30718|
|13|29|570931|42282|42975|43028|
|13|30|541833|39035|40065|39642|

## 5. Islands, sectors and helpers

Use (1) and the upper bound F(1) < 0.020529465 from 038. For an
actual number N of islands, any j of them together occupy at least

    P₁ − (N−j) F(1).

For example, at 34 islands on eleven bases and at most 29 rays
every single island exceeds 0.01590, and the largest exceeds
0.02039. More generally, if some islands have total area y, the
others must carry at least P₁−y. For a sector with r islands the
upper bound F(r) from 038 is often substantially smaller than r F(1).
At the displayed minimum N, **all sectors are distinct** for
T = 10,11,13 and there is at most one repetition for T = 12.
For T = 10 on at most 29 rays, even 41 islands must still occupy
all 40 sectors. These comparisons use the concavity of F. Each
repetition costs at least 2F(1)−F(2) from the sum N F(1).

To count sectors without fixing N, make a stronger choice of blockers.
At a unique failure of base A, each axis a of A has a selected
perpendicular ray y which belongs to some base missing a. Otherwise
delete every selected neighbour of a and add a. Every base losing
a selection contains a and is repaired, as is A, a contradiction.

Any such supporting base is disjoint from A. If it contained another
axis b of A, then y would be perpendicular to both a and b and hence
the third ray of A. This is impossible for a selected y. The same y
**may also belong to a base containing a**. Count y just once for A
using one disjoint supporting base.

Between two disjoint bases there is at most one perpendicular pair.
Two at the same end would force a coincident ray. Two with distinct
ends give a four-cycle, impossible because two distinct rays have
only one common perpendicular. Thus each helper y used for A
consumes a different disjoint supporting base. The number h_A of
different helpers used satisfies

    h_A ≤ T−1 − ∑_{v in A} (dᵥ−1),
    ∑ h_A ≤ T(T+2) − D ≤ T(T+2) − D₀.

Indeed, different bases can share at most one ray. It suffices to
choose one helper per axis on each island.

There are two relative signs for each of the three axes of A. The
six sign slots correspond to the six pairs of sectors, since each
sign is usable in two sectors and each pair of sectors agrees on
one sign. For t occupied sectors, the positive numbers of uses of
the slots among those sectors are

| t | uses |
|---:|:---|
|0|none|
|1|1,1,1|
|2|2,1,1,1,1|
|3|2,2,2,1,1,1|
|4|2,2,2,2,2,2|

For a slot with r uses and k ≥ 1 helpers in it, (1) of 038 charges
at most r F(k)/3 area. Maximize the sum of these charges over the
slots with total helper count h_A ≤ T−1. Then add T such bounds,
retaining just the total occupied sectors and total helpers and
imposing the displayed global upper limit. The smallest counts that
can pay the required P₁ give the final two columns of the first table.
The computation concerns only integer counts, independent of any
graph generation.

## Verification

Run `python3 -B harmonic_overlap.py` here with Python 3.10 or later
and assertions enabled. [The certificate](harmonic_overlap.py)
uses only integer and rational operations and the adjacent
[038 evaluation](check.py) for the sector comparisons. The exact
coefficients U,V,aₗ and bₗ are at the top. The latter are the
integer vectors in B divided by 10¹⁰. The code searches for t on
a grid of millionths and verifies the inequality in (4) directly.

For the polynomial checks, ordinary power coefficients pⱼ of a
degree-n polynomial become Bernstein coefficients

    cᵢ = ∑_{j≤i} pⱼ binom(i,j) / binom(n,j).

On [0,1] the Bernstein basis is nonnegative and sums to one.
The script halves intervals by the de Casteljau recurrence with
integer numerators. In the lens check the line extrapolated from
the preceding equal-width interval lies below the convex H. Use
the zero line on the first interval. Lower bounds on the line are
obtained by rounding down H at the left endpoint and up at the
preceding endpoint. The inverse cosines are enclosed by bisection
in multiples of π/2⁴⁰, using integer square roots and the half-angle
formula for the cosines. This verifies Q ≤ H on 1,761 intervals.

For the two simplex checks, use barycentric coordinates yᵢ ≥ 0
summing to one. The failed region has xᵢ = (1−yᵢ)/2. Up to permutation
the hit region has x = ((1+y₁)/2,y₂/2,y₃/2). For a sum of univariate
degree-n polynomials in yᵢ the triangular Bernstein coefficients are
the sums of their respective coefficients with indices i+j+k=n.
This follows by expanding the factors (1−yᵢ) as the sum of the
other two coordinates. Bisecting the three sides gives three corner
triangles and one central triangle. In the central triangle each
coordinate is a reversed lower half. These checks cover closed
simplices and need no assumption on boundary values.
