# Three perpendicular poles, each missing one basis

Consider twelve distinct required orthogonal triples of real rays in
dimension three. A colouring selects one ray per triple and at most
one per perpendicular pair. Write r(x) for the number of required
triples at x, n for the number of rays with r(x) positive and
D = Σ r(x)². A pole p selects x if |p·x| > 1/√2, using unit vectors.
Call p good when it misses exactly one required triple.

**Theorem, computer-assisted constants.** If the system is
uncolourable and n ≤ 32 there is a whole orthonormal frame of good
poles. For a uniformly random frame the probability of this event
is strictly greater than the bounds below.

| n at most | D at least | Three good poles |
|---:|---:|---:|
| 29 | 50 | 2.24% |
| 30 | 48 | 1.56% |
| 31 | 46 | 0.88% |
| 32 | 44 | 0.20% |

More generally for D ≥ 44 the bound is

    min(0.024, 0.002 + 0.0034 (D−44)).                         (1)

The only hypothesis about colourings needed for the probability
bound is that every cap misses at least one triple. No minimality
or enumeration assumption enters. The table follows from
D ≥ 108−2n by summing r² ≥ 3r−2 on the covered rays.

## 1. What the frame gives

Label a ray by the index of the pole selecting it. At most one
pole can select any ray. Perpendicular rays cannot carry the
same label. Ignore rays in no required triple.

* Each of the three classes has weight 11, counting a ray x with
  weight r(x). In each class representatives can be oriented so
  **all mutual inner products are positive**. Orient them towards
  the corresponding pole, at angles strictly less than 45°.
* The unlabelled rays have **total weight three**. Deleting these
  at most three rays leaves a proper three-colouring of the entire
  covered graph. In particular at least nine triples are fully
  labelled. The three missed triples may coincide.
* In an uncolourable family **each unlabelled ray has neighbours
  of all three labels**. Otherwise choose a missing neighbour
  label i. Every triple containing this ray misses i. There is
  just one such failure, so adding this ray to class i repairs it.
  In fact at a failure every ray in the failed triple needs a
  blocker in a disjoint supporting triple, by the exchange in
  [039, §5](../islands/039-harmonic-overlap.md).
* In a flat family, meaning r ≤ 2, the unlabelled rays are either
  one twice-used ray and one private ray, or three private rays.
  These are the possibilities in the two slow twelve-base patterns
  of [032c](../flat-cost/032c-inside-the-slow-patterns.md).

This adds a third simultaneous selection to the pair in
[039g](../islands/039g-two-perpendicular-poles.md). The pair result
can require different failures and applies to larger basis counts.
Here the frame is free to rotate. Its axes need not be system rays.

## 2. An estimate for three poles from a two-point function

Use uniform spherical probability σ, c = 1/√2 and ρ = 1−c.
Let M(p) be the number of missed triples, A the indicator of M = 1
and X = (M−2)₊. We have

    M ≥ 1,           A−X = 2−M,           AX = 0,
    d = ∫ M−1 = 11−36ρ,                   B = 1−d,
    a = ∫ A ≥ B,     x = ∫ X = a−B,       V = Var(M).

In particular

    ∫ MX = V−d(1−d)+x.                                          (2)

Indeed (M−1)X = (M−1)(M−2) pointwise.

Let C(s) be the probability that two randomly rotated poles of
inner product s are both good. Let pᵢ be the probability that
exactly i of the three axes of a random orthonormal frame are good.
The first two factorial moments give

    2C(0)−a = p₃−p₁/3 ≤ p₃.                                   (3)

The task is to get C(0) above a/2. Using the area alone and the
degree-two bound in 039g still leaves a gap. We keep the relation
of the good region to the actual rays beyond degree two, and test
pairs of poles with many failures against each other.

## 3. Coupling three harmonic expansions

Use real spherical harmonics with respect to σ and write Pₗ for
Legendre polynomials with Pₗ(1) = 1. All functions are even. A
subscript l denotes orthogonal projection to degree l. Write

    Y = A−X,      vₗ = ‖Aₗ‖²,      mₗ = ‖Yₗ‖²,
    wₗ = ⟨Aₗ,Yₗ⟩,                  eₗ = ‖Xₗ‖² = vₗ−2wₗ+mₗ.

Unless otherwise indicated the following sums are over positive
even degrees. By Parseval and the circular mean formula used in
[039g, §1](../islands/039g-two-perpendicular-poles.md),

    C(s) = a² + Σ Pₗ(s) vₗ,
    Σ vₗ = a(1−a),     Σ mₗ = V,      Σ wₗ = ad.                (4)

For the last equality use AY = A and ∫ Y = B. The series in
(4) converge absolutely, by Cauchy–Schwarz for the mixed sum.

Use the unnormalised measure μ = Σ r(y) δᵧ on the rays, mass
36, choosing either representative of each ray. Only even kernels
are integrated. We have ∫ yyᵀ dμ(y) = 12 I. Thus the degree-two
moment vanishes. For l ≥ 2 even put

    λₗ = ∫[c,1] Pₗ(s) ds = (Pₗ₋₁(c)−Pₗ₊₁(c))/(2l+1).

Since Y is the weighted sum of cap indicators minus 10, the
spherical addition formula gives

    Yₗ(p) = (2l+1) λₗ ∫ Pₗ(p·y) dμ(y),
    mₗ = (2l+1) λₗ² ∫∫ Pₗ(y·z) dμ(y)dμ(z),
    wₗ−mₗ = (2l+1) λₗ ∫∫ X(p) Pₗ(p·y) dσ(p)dμ(y),
    eₗ = (2l+1) ∫∫ X(p) X(q) Pₗ(p·q) dσ(p)dσ(q).             (5)

Indeed the degree-l projection kernel is (2l+1) Pₗ(p·q).
Project one cap using its axial symmetry and evaluate at its
centre to get its coefficient. The last two lines then use
wₗ−mₗ = ⟨X,Yₗ⟩ and eₗ = ⟨X,Xₗ⟩. In particular Y₂ = 0.

**Large a.** We can already handle a ≥ 0.645. We have
v₂ = e₂ ≤ 5x². For even l ≥ 4, Pₗ(0) ≥ −5/16 by the recurrence
at zero, with the most negative value at l = 6. Hence

    C(0)−a/2 ≥ a²−a/2−(5/16)a(1−a)−(15/16)(a−B)² > 0.012.     (6)

The checker verifies the value and positive derivative at 0.645
and positive second derivative. In particular (6) also suffices
for any smaller number of triples, with the corresponding
B = 2−T(1−3ρ) ≥ 0.665 and the same cap-cover hypothesis.

## 4. A certificate of quadratic inequalities

The rest of the proof concerns B ≤ a ≤ 0.645. The data are the
small rational table at the top of [check_three.py](check_three.py).
This section spells out what each column certifies.

For three equally spaced points on a great circle with consecutive
inner product s, disagreement at the ends requires disagreement
on at least one step. Averaging the three indicators gives

    2 C(s)−C(2s²−1)−a ≤ 0.

Use the four positive weights (s,b) in BENDS, and set

    Fₗ = Pₗ(0) + Σ_(s,b) b (2 Pₗ(s)−Pₗ(2s²−1)−1).

Adding the inequalities to C(0)−a/2 gives

    C(0)−a/2 ≥ a²−a/2 + Σ Fₗ vₗ.                              (7)

Let t be the constant T in the checker. For each degree take the
row (l,hₗ,Uₗ,Rₗ), using the final row (0,0,u,r) at every even
degree above 40. The first check is

    Fₗ vₗ ≥ t vₗ − hₗ eₗ + Uₗ wₗ + Rₗ mₗ.                    (8)

Indeed the difference is a quadratic form in Aₗ and Yₗ. Its
matrix has diagonals Fₗ−t+hₗ and hₗ−Rₗ, off-diagonal
−hₗ−Uₗ/2. The checker verifies positive semidefiniteness for
every positive even degree. It uses exact recurrence below 240.
Above and including 240, each |Pₗ(s)| is bounded by the square
root of

    P₂₄₀(s)² + (P₂₄₁(s)−s P₂₄₀(s))²/(1−s²),

using monotonicity proved in [039g, §2](../islands/039g-two-perpendicular-poles.md).

Sum (8), keeping u Σ wₗ + r Σ mₗ = uad + rV separately. Since
w₂ = m₂ = 0, the resulting bound is

    C(0)−a/2 ≥ a²−a/2+t a(1−a)+uad+rV − Σ hₗ eₗ
               + Σ_{l=4,6,…,40} [gₗ mₗ + bₗ(wₗ−mₗ)],           (9)

where gₗ = Uₗ+Rₗ−u−r and bₗ = Uₗ−u. The three sums involving
eₗ, wₗ−mₗ and mₗ will use three different measures from (5).

## 5. Three polynomial tests

**Two excess poles.** The checker verifies on [0,1] that

    Σ (2l+1) hₗ Pₗ(s) ≤ χ.

Integrating against X(p) X(q) with s = |p·q| gives
Σ hₗ eₗ ≤ χ x². The coefficients have both signs. Bounding
the norms separately would lose the information that the same
two poles supply all the angles in this test.

**One excess pole and a basis.** Define the even polynomial

    L(s) = Σ bₗ (2l+1) λₗ Pₗ(s),       l = 4,6,…,40.

For nonnegative zᵢ summing to one the checker verifies

    Σᵢ L(√zᵢ) ≥ f₁   if max zᵢ ≤ 1/2,
    Σᵢ L(√zᵢ) ≥ f₀   if max zᵢ ≥ 1/2.

Here f₁ = f₀+J−r with J the positive constant in the checker.
Take zᵢ the squared projections of p onto a basis. Summing over
the twelve bases, integrating with density X and applying (2)
gives

    Σ bₗ (wₗ−mₗ) ≥ (f₁−f₀)(V−d(1−d)) + (f₁+11f₀)x.             (10)

**Two actual rays.** Let H(s) be the probability a pole selects
two rays of absolute inner product s. The lens formula and its
convexity are in [039, §2](../islands/039-harmonic-overlap.md).
In particular H(1) = ρ and

    V = ∫∫ H(|y·z|) dμ(y)dμ(z) − (36ρ)².

After (10) the coefficient of V is r+f₁−f₀ = J. Put

    K(s) = Σ gₗ (2l+1) λₗ² Pₗ(s),      l = 4,6,…,40.

The last polynomial check, again on [0,1], is

    J H(s) + K(s) − a₂ P₂(s) ≥ a₀.

The P₂ term integrates to zero. On the diagonal, of mass D,
use the exact value a₁ = Jρ+K(1)−a₂. Thus

    JV + Σ gₗ mₗ ≥ (36²−D)a₀ + D a₁ − J(36ρ)².                (11)

## 6. The last scalar estimate

Substitute these three bounds into (9). The right side becomes

    a²−a/2+t a(1−a)+uad−χ(a−B)²
    −(f₁−f₀)d(1−d)+(f₁+11f₀)(a−B)
    +(36²−D)a₀+D a₁−J(36ρ)².

This is concave in a. At D = 44 even the endpoints 0.544 and
0.645 give more than 0.001048. The gain per additional diagonal
unit exceeds 0.001718. Use B > 0.544, (6) and (3), rounding these
last two constants down to 0.001 and 0.0017. This proves (1).

## Verification

Run the following command in this directory.

    python3 -B check_three.py

The checker needs only the Python standard library and the
[039 rational routines](../islands/harmonic_overlap.py). It
uses Bernstein coefficients with exact subdivision. For the
triangle checks it tests √2 L, whose coefficients are rational,
rounding the lower targets upwards. It uses the two triangles
described in 039, with a choice of largest coordinate in the hit
case. The lens check uses extrapolated secants of the convex
function H. The four checks finish on 22, 34, 73 and 472 cells
respectively. The numerical search that suggested the certificate
is unnecessary for verification.
