# Every direction works through fourteen bases

Require exactly one selection on each of T real orthonormal bases
and at most one on every perpendicular pair. Let c = 1/√2 and
select the rays x with |q·x| > c using a unit pole q.

**Theorem.** In an uncolourable family with **T ≤ 14**, for
**every direction p**, some cap selects p and hits all but one
of the required bases. The direction may be external to the
family. In particular **all the rays in any one plane can be
switched off simultaneously** at the cost of just one failure.
Take p normal to the plane. No assumptions on order, criticality
or sharing are needed.

More precise counts follow. An island is a connected open region
with constant selection of the covered rays, missing exactly one
basis. The entries count **different islands** containing generic
poles obeying a prescription. The rays prescribed may be arbitrary.
At a covered ray, the prescription then holds throughout the
island. For an external ray only the indicated pole needs to work.

| T | any one at 1 | any one at 0 | any two at 0 | x at 1, y at 0 when ∣x·y∣ ≤ 0.22 |
|---:|---:|---:|---:|---:|
|11|6|19|9|4|
|12|4|15|6|2|
|13|2|11|4| |
|14|1|7|2| |
|15| |3| | |

For a perpendicular pair the first column already guarantees
the zero once the one is prescribed. These results
improve the KS applications of [039d](039d-thirty-four-rays.md).
In particular a basis of a twelve-base uncolourable system must
have each of its three members selected on at least four distinct
islands, with no island counted twice for that basis.

Only the assertion for a prescribed **one at T = 14** uses a
polynomial of degree above two. Its proof is in §3. Uncolourability
can everywhere be weakened to the hypothesis that no cap hits
all T bases.

## 1. A weighted average that gives every basis the same cost

Use uniform spherical probability σ and unit representatives.
Write M(q) for the number of failed bases, A for the region M = 1,
and

    ρ = 1−c,       g = 1−3ρ = 3c−2,       B = 2−Tg.

Consider the probability density 3(p·q)² for any fixed unit p.
Then the selection probability of x is exactly

    a + b(p·x)²,       a = 1−5c/4,      b = 3c/4.                 (1)

Indeed at fixed t = |q·x|, uniform in [0,1], the mean of (p·q)²
over azimuth is

    t²(p·x)² + (1−t²)(1−(p·x)²)/2.

Integrate from c to 1 and multiply by three. Summing (1) on an
orthonormal basis gives 3a+b = 3ρ. The selections within a basis
are disjoint. Thus **each basis still costs exactly g in failure
probability, for every p**.

As M ≥ 1 we have 1_A ≥ 2−M. Consequently

    ∫_A 3(p·q)² dσ(q) ≥ B     for every p.                      (2)

Equivalently the least eigenvalue of ∫_A qqᵀ dσ(q) is at least
B/3. The trace alone is the ordinary expected failure argument.
The full matrix also gives the following rule. For finite sets
P of desired ones and Z of desired zeros, let E be the part of
A obeying every prescription. By a union bound,

    ∫_E 3(p·q)² dσ(q) ≥
        B − Σ_{x∈P} [1−a−b(p·x)²] − Σ_{z∈Z} [a+b(p·z)²].        (3)

Optimizing over p only takes the largest eigenvalue of
Σ_{x∈P} xxᵀ − Σ_{z∈Z} zzᵀ. This works even for a long list.
Adding any number of zeros perpendicular to a prescribed one
is always free, since selections are independent.

## 2. Turning mass into counts

A set of area u has mass at most 1−(1−u)³ under 3(p·q)².
Indeed |p·q| is uniform in [0,1] and the upper tail maximizes
the integral. By [038](038-sharp-island-area.md) the area per
island is at most F = 0.020529465. Ignore finitely many boundary
circles. If the right side of (3) exceeds 1−(1−jF)³ and jF ≤ 1,
there must be at least j+1 islands.

* For one positive prescription take it as p. The cost in (3)
  is c/2. For two zeros take a common normal p, giving cost 2a.
* For **one zero z**, average (2) over two perpendicular choices
  of p in z⊥. The density becomes 3(1−(z·q)²)/2. The cost of z
  remains a. Now the largest mass of a set of area u, attained
  by the equatorial strip, is (3u−u³)/2. Use this in place of
  1−(1−u)³. For instance at T = 12 this forces area above
  0.29381 and at least fifteen islands.
* With x at one and y at zero the largest eigenvalue of
  xxᵀ−yyᵀ is √(1−(x·y)²) by its trace and squared trace.
  So the optimal cost is 1−b√(1−(x·y)²). Even one island
  suffices for existence. This works for |x·y| ≤ 0.775
  at T = 11 and |x·y| ≤ 0.511 at T = 12.

There is also a useful radius version of (2). For any p and
any d in [0,1], the integral on the part of A with |q·p| > d
is at least B−d³. Hence A approaches every direction to within
acos(B^(1/3)) whenever 0 < B < 1. These radii are approximately
29.18°, 35.27° and 41.36° at T = 11,12,13. Every cluster of
directions in an open cap of radius 45° minus this radius about
p can be selected simultaneously with one failure. Use a
slightly smaller d than B^(1/3) and the triangle inequality.
This last assertion concerns finite clusters.

## 3. Crossing the fourteen-base threshold

Use T = 14. For any direction p write Iₚ(q) for the selection
indicator of p. Since M ≥ 1 and integer,

    1_{A and p selected} ≥ 1 + Iₚ − M.

The quadratic average gives 2−14g−c/2 < 0. Instead weight
the last inequality by the nonnegative polynomial K(p·q) below.
Keep the notation Jₗ, Pₗ, K and s of
[039d §2](039d-thirty-four-rays.md). Use D = 1.0004 and these
coefficients hᵢ in order from degree 2 to degree 24, divided
by 10⁷.

    22598640   2364709  -1330310   -5956553   2849557  16019264
    -8063778 -17673712   5395961    8603506  -1877488  -2085515

The verified polynomial bounds are

    0 ≤ K(t) ≤ 5,        −1 ≤ t ≤ 1,
    Σᵢ s(√xᵢ) ≥ −4749/10⁶,       Σᵢ xᵢ = 1,   xᵢ ≥ 0.

For a basis use xᵢ = (p·bᵢ)². By the same azimuth integral
as 039d, the weighted integral of its failure indicator is
at most Dg + c·4749/10⁶. The integral of Iₚ is Dρ + c s(1).
Consequently

    5 σ(A and p selected)
        ≥ D (1+ρ−14g) + c [s(1)−14·4749/10⁶]
        > 0.0002188.

This proves positive area. The polynomial is just one fixed
density for **all** families. A linear program on samples of
the simplex helped find it. The check covers the continuous
simplex.

## 4. Verification

Run `python3 -B prescribe.py` in this folder. The
[checker](prescribe.py) uses the polynomial arithmetic in
[caps.py](caps.py) and [039](039-harmonic-overlap.md).
It compares the rational upper capacities at (n−1)F with
the lower masses in (3). For §3 it checks the coefficients in
the variable t² after subdivision in the Bernstein basis.
The lower and upper bounds on K use 10 and 2 subintervals.
The sum of three copies of s uses 376 triangles. All comparisons
use integers or rationals.
