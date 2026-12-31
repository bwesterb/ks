# Thirty-four rays put eleven in one open cap

**Theorem.** Take any list of 34 real rays in dimension three,
allowing repetitions. Some unit p satisfies |p·x| > 1/√2 for
at least eleven entries x, represented by unit vectors. In
particular those eleven occurrences are mutually nonorthogonal.

Here a cap is projective, so it lifts to two antipodal spherical
caps of radius 45°. This is a one-sided discrepancy bound. For a
list of length W the average number of selections is Wρ, where
ρ = 1 − 1/√2. In each row below we can **beat the rounded-up
average by one**. No bases or incidence hypotheses are needed.

| W | ceiling of Wρ | achieved at least |
|---:|---:|---:|
|10|3|4|
|17|5|6|
|34|10|11|
|58|17|18|
|75|22|23|
|99|29|30|
|116|34|35|

## 1. Prescribing zeros and ones

Require one selection per listed orthonormal basis and at most
one per perpendicular pair. The caps give independent selections
simultaneously for all pairs. Make a list of the three occurrences
per required basis. Its cap count Y equals the number of bases
hit, including when a single selected ray hits several bases.
Strict selections persist under small perturbations, so the pole
can always be made generic.

* **Twelve uncolourable bases.** Prescribe **any two rays** in
  the list to be zero. There is a cap obeying those prescriptions
  and hitting exactly eleven bases. Delete one occurrence of
  each ray. The 34 remaining entries give at least eleven hits.
  The original count cannot exceed eleven, so neither deleted
  occurrence is selected. This covers two rays of the same
  basis, shared rays, and also a single prescription by adding
  a second one. For example, for any basis one can ensure that
  it either misses or selects a particular one of its members
  while losing just one basis overall.
* **Eleven uncolourable bases.** Prescribe **any ray v** as a
  one, even outside the list. A cap can select v and hit ten
  bases. Indeed add v as entry 34. At most ten of the first
  33 occurrences can be selected. Thus the union of the
  one-failure islands of [038](038-sharp-island-area.md) comes
  strictly within 45° of every direction.
* For **four bases**, deleting two occurrences still permits four
  hits by the first row. Thus **any two prescribed zeros on the
  covered rays** can be respected while hitting all four bases
  by a cap. For **six bases**, any single prescribed zero on the
  covered rays works by the second row. Here uncolourability
  plays no role.
* At **25 bases** a cap always misses at most two, and at
  **33 bases** at most three. At 20 bases delete two occurrences
  before finding eighteen hits. In this last case if no cap can
  do better than eighteen, the two deleted entries must both
  be absent. Similarly at 39 bases a single occurrence can be
  deleted before finding 35 hits.

In the first two bullets it suffices that every cap misses at
least one basis. Conversely, for 12 bases if some **pair** of
covered rays meets every cap selection hitting exactly eleven
bases, then some cap hits all twelve. The result gives no freedom
yet to prescribe *which* basis is missed.

## 2. A small maximum would force a large minimum

Let c = 1/√2. Set Y(p) = #{x : |p·x| > c} with repetitions.
Take uniform probability σ on the unit sphere. Assume Y ≤ m
everywhere. Use the even Legendre polynomials Pₗ, Pₗ(1) = 1.
For positive even l put

    Jₗ = (1/c) ∫[c,1] Pₗ(t) dt.

These are rational. Indeed the integral on [0,1] vanishes, and
integrating even powers to c then dividing by c only uses c².
Take the two polynomials

    K(t) = D + Σᵢ hᵢ P₂ᵢ(t),
    s(t) = Σᵢ hᵢ J₂ᵢ P₂ᵢ(t).

Use either of these rows, with exact finite decimals.

| D | h₁,h₂,… | a | b |
|---:|:---|---:|---:|
|106|−19, −163, 49, 36|1.12|−13|
|629|−36, −214, −15, −338, 72, −197, 100|2.35|−11.68|

The elementary polynomial inequalities checked below are

    K ≥ 0,    s ≥ a on [0,c],    s ≥ b on [c,1].                 (1)

Average around p. The
[addition theorem](https://dlmf.nist.gov/14.30.E9) gives

    ∫ K(p·q) Y(q) dσ(q) = D Wρ + c Σₓ s(p·x).

For clarity, fix x as pole and first average Pₗ(p·q) over the
azimuth of q at fixed q·x = t. Only the zonal term survives, giving
Pₗ(p·x)Pₗ(t). The two caps then give the integral defining cJₗ.
The left side is at most Dm by nonnegativity. The right side
is at least DWρ + c[Wa − (a−b)Y(p)]. Thus **at every p**

    Y(p) ≥ [Wa − D(W − √2(W−m))]/(a−b).                        (2)

This includes poles with ties, since (1) uses s ≥ a also at c.
Rounding up at this step is useful. For example Y ≤ 10 at
W = 34 forces **Y ≥ 4**, and Y ≤ 3 at W = 10 forces **Y ≥ 1**.
The same calculations show that if 30 rays have at most nine
in a cap then every pole selects at least one, and if 27 have
at most eight then every pole selects at least two.

## 3. Contradiction from the variance

Let k be any integer lower bound from (2). Averaging the
nonnegative product (m−Y)(Y−k) gives

    Var Y ≤ (m−Wρ)(Wρ−k).                                       (3)

For the other direction use the two-ray intersection probability
H(t) of [039 §2](039-harmonic-overlap.md), with t = |x·y|. Let

    Q(t) = q₀ + Σᵢ qᵢ P₂ᵢ(t) ≤ H(t),       qᵢ ≥ 0.

Write wₓ for the multiplicity of a distinct ray, and R = Σₓ wₓ².
Summing the minorant over all ordered pairs and correcting the
coincident ones with H(1) = ρ gives

    Var Y ≥ W²(q₀−ρ²) + R(ρ−Q(1)).                              (4)

Indeed every nonconstant harmonic adds a nonnegative squared norm
by the addition theorem. The last coefficient is positive so
R ≥ W suffices. No isotropy assumption on the rays was made.

Here are strict lower and upper bounds in millionths. The first
kernel in (1) handles W = 10 and the second handles all other
rows. Use the small minorant for 10, the one from 039 for
17,34,58 and the large one for the last three rows.

| W | m | k | (4) above | (3) below |
|---:|---:|---:|---:|---:|
|10|3|1|166868|137085|
|17|5|2|192714|62013|
|34|10|4|276187|248051|
|58|17|9|208056|97398|
|75|22|11|397077|362005|
|99|29|17|412917|42844|
|116|34|18|391509|389592|

The bounds contradict each other, proving the theorem.

## 4. Checking the constants

Run `python3 -B caps.py` with assertions enabled in this folder.
The exact rational coefficients for (4) are at the top of
[caps.py](caps.py), using [harmonic_overlap.py](harmonic_overlap.py)
from 039. For instance the degree-ten minorant has coefficients
(84370,155466,0,17936,0,4270) divided by 10⁶, starting with P₀.

For (1), use the variable t², change each interval linearly to
[0,1], then certify nonnegative Bernstein coefficients after
bisection. For (4), use t itself and the convex lens check of
039, which uses rational bounds on the inverse cosines. The three
minorants need 71, 1761 and 1459 intervals respectively. The
verification uses integer and rational operations only.
