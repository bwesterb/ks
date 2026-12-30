# Ten required bases always have a colouring

**Theorem.** In real dimension three any family of at most ten
required bases can be coloured. Impose at most one 1 on every
orthogonal pair of rays and exactly one on each required basis.
There is no restriction on the number of rays or on the number of
additional geometric bases.

This proves **at least eleven required bases**. It covers the case
where some actual orthogonal triples have no requirement of a 1.
For the earlier results see [bases](../../writeup/bases.md#exactly-ten-bases)
and [round 26](../../notebook/26-what-a-base-does.md). The present proof
uses no enumeration of graphs and no library of forbidden subgraphs.
The only computation verifies inequalities for functions of one or
two angles. Run `python3 -B check.py` in this directory.

The idea is to average the failure count over all directions while
also averaging angles over **all pairs of bases**. To make many local
failures, a ray wants its perpendicular neighbours spread evenly in
its perpendicular plane. This would prescribe the same few angles
in many different pairs of bases. Two restrictions on those angles
make that expensive. Legendre polynomials impose a global constraint.
Also, two neighbours close to each other at one ray impose a precise
angle in a different pair of bases.

## 1. Which neighbours matter

It is enough to prove the theorem with exactly ten distinct required
bases, since one can add bases and later restrict a colouring. Keep
only rays in them, setting the others to zero afterwards. Bases may
share rays. Distinct rays have at most one common perpendicular ray.

Call two bases **in contact** when they are disjoint and there is a
right angle between them. The perpendicular pair is unique. Two pairs
with a common end would identify that end with the third ray of the
other base. Two with distinct ends would give a 4-cycle, impossible
by uniqueness of a common perpendicular. Write E for the number of
pairs of bases in contact, H for the number sharing a ray, and U for
the remaining pairs. Thus E + H + U = 45.

For a base A and x in A, mark the rays y from contacts with x. That
is, for each B in contact with A by x ⟂ y, mark y in the plane
perpendicular to x. If y occurs more than once for (A,x), keep it
once and fix one supplying B. There are at most 2E marks across all
incidences (A,x).

Use the [takeover rule of round 35](../../notebook/35-taking-over.md).
Take p uniform on the sphere and process rays in decreasing order of
strength |p·x|. Ties have measure zero. Maintain an independent set
of ones. When processing x, accept it and remove all currently selected
neighbours unless some such neighbour y belongs to a required base B
missing x. In that case refuse x. Every base already hit remains hit,
because any base losing its chosen ray contains x.

If the final selection misses A, its strongest member x was refused
by a stronger y. This y cannot be in A. The base B witnessing refusal
cannot meet A at a second ray z either, since then y would be
perpendicular to x and z, putting y in A. Thus y is a mark at (A,x).
Consequently in an uncolourable family

    1 ≤ Σ_(A,x) Pr[x strongest in A, some mark stronger than x].    (1)

This step is why shared bases incur no marks merely for sharing.

## 2. A sum of gaps

The two mates of x in A divide the projective circle in its
perpendicular plane into two quarters of length π/2. In each quarter
put the marks in angular order 0 < t₁ < … < tₘ < π/2. Put t₀ = 0,
tₘ₊₁ = π/2 and

    f(u) = 2 asin(sin(u/2)/√2)/π,
    Q = Σ_{i=0}^m f(tᵢ₊₁−tᵢ) − f(π/2).

The probability in (1) is the sum of Q for the two quarters. Indeed
|p·x| is uniform in [0,1] independently of the projected azimuth,
uniform modulo π. At azimuthal distance s from the closest mate or
mark, some such ray beats x just when

    |p·x| < cos s / √(1+cos² s).

A gap of length u contributes twice the integral from 0 to u/2,
divided by π, giving f(u). Subtracting the value with only mates
leaves exactly the event in (1).

We use an endpoint function G on [0,π/2], symmetric under
t ↦ π/2−t and nonpositive, and a nonnegative function Φ vanishing on
[π/4,π/2]. Both are specified below. In each quarter

    Q + Σ_i G(tᵢ) − Σ_{i=1}^{m−1} Φ(tᵢ₊₁−tᵢ)
       ≤ A₀ + (m+1) ε.                                           (2)

The G sum is over marks only. The Φ sum is only over consecutive
marks, excluding gaps to the endpoints. We will account for all
positive Φ terms by looking at the bases supplying the two marks.
A discarded duplicate mark can be restored in the G sum because
G ≤ 0. No new Φ term is added for duplicates.

## 3. Angles averaged over pairs of bases

Let Pₗ denote the Legendre polynomial with Pₗ(1) = 1. Use four
positive coefficients λₗ at degrees 4,10,14,26 and put

    K(s) = Σₗ λₗ Pₗ(s),
    J(B,C) = Σ_{b∈B,c∈C} K(b·c),
    D = 3 K(1) + 6 K(0).

Sign choices for unit representatives do not matter. The matrix J
is positive semidefinite by the spherical addition formula, recalled
in §6. Its diagonal is D. Thus J(B,C) ≤ D and the sum of all entries
is nonnegative. Separating the ten diagonal terms and the pairs not
in contact gives

    −2 Σ_contacts J(B,C) ≤ (10 + 2H + 2U) D.                      (3)

For a contact between B and C by b₀ ⟂ c₀, let x,y in [0,π/4] be
the two mark angles, each measured from the closer mate. Put
a = cos x, b = sin x, c = cos y, d = sin y. The nine absolute inner
products between the bases are, as a multiset,

    0, a, b, c, d, ac, ad, bc, bd.                              (4)

Indeed the other two rays of each frame are a rotation in the plane
spanned by the opposite contact end and the common normal to b₀,c₀.
For the four products the only contribution is along that normal.
Write J(x,y) for the sum of K on the list (4). Our second angular
inequality is

    2 J(x,y) + Φ(acos(cos x cos y)) − G(x) − G(y) ≤ P₀.          (5)

## 4. Paying for the gaps between marks

Consider a positive Φ term at (A,v), between two marks b,c supplied
by B,C respectively. The supplying bases are distinct, since a
contact gives just one mark. Write δ for the gap. Then

    0 < δ < π/4,      |b·c| = cos δ > 1/√2,      v ⟂ b,c.

Group these terms by the unordered pair B,C and by the unordered
pair of rays b,c with their respective suppliers.

First count only one copy of any such group.

* If B,C share a ray, there is no contribution. If one of b,c is
  their shared ray, the two distinct marks are perpendicular.
  Otherwise their common normal is the shared ray, impossible since
  v is in neither B nor C.
* If B,C are disjoint without contact, at most three entries in
  their matrix of absolute inner products exceed 1/√2, by the sum
  of squares in each row. Charge at most 3 max Φ.
* If B,C are in contact, neither mark can be an endpoint of that
  contact. If both were, they would be perpendicular. If just
  b were, its contact partner in C would be perpendicular to b
  and to c, so would equal v. This is impossible. Thus we are in
  the four-product part of (4), where only ac can exceed 1/√2.
  There is at most one term and (5) covers it.

Now account for repetitions. The pair b,c determines v uniquely.
Within any one base A containing v this gap occurs at most once.
For a group repeated r times, its r−1 additional copies can be
charged to distinct pairs of those r bases, all sharing v. For
each fixed sharing pair A,A′ there are at most seven such charges.
Indeed the repeated groups charged to this pair use marks in A with
suppliers different from both A and A′. There are at most eight
such marks, one per supplying base, and at most seven consecutive
gaps among them across the two quarters. The common ray of A,A′ is
unique. This argument also allows multiplicity greater than two.

Hence the entire Φ sum is at most

    Σ_contacts Φ(acos(cos x cos y)) + (3U + 7H) max Φ.            (6)

## 5. The contradiction

There are 60 quarters and at most 60 + 2E ≤ 150 gaps. Sum (2),
include duplicates only in the G sum, and use (6), (5) and (3).
The right side of (1) is at most

    60 A₀ + 150 ε + 10 D + E P₀ + (H+U)(2 D + 7 max Φ).

Here are certified upper bounds in units of 10⁻¹¹.

| Quantity | Upper bound |
|---|---:|
| A₀ | 1,152,857,207 |
| ε | 36,000 |
| D | 193,841,971 |
| P₀ | 641,561,369 |
| max Φ | 17,574,016 |
| 2 D + 7 max Φ | 510,702,054 |

The contact cost is the larger of the two, so even charging all 45
pairs at that rate gives at most **0.99985513735**. This contradicts
(1) and proves the theorem subject to the angular checks below.

For other values of T the same argument gives the necessary condition

    1 ≤ 6T A₀ + (6T+2E) ε + T D + E P₀ + 2(H+U) D
        + (3U + max(0,T−3)H) max Φ.                              (7)

One must use the actual number of pairs of required bases in
contact, which can count a single orthogonality several times when
rays are shared. This inequality alone does not force 31 rays.

## 6. Positivity and the derivative estimate

Here is a short justification to make the harmonic input explicit.
Normalize area measure σ on the unit sphere to mass one. For a fixed
unit w and variable unit v, with p uniform on the sphere, the average
of Pₗ(w·p) at fixed v·p = t is

    Pₗ(w·v) Pₗ(t).

Indeed, averaging powers of
(w·v)t + √(1−(w·v)²) √(1−t²) cos θ
in θ gives a polynomial of degree at most l because odd powers of
cos θ disappear. It is orthogonal on [−1,1] to every tʲ with j < l.
To see this, integrate the product on the sphere in the opposite
order, averaging (v·p)ʲ first at fixed w·p. That average has degree
at most j, and Pₗ is orthogonal to lower degrees with respect to the
uniform measure by Rodrigues' formula and integration by parts.
The value at t = 1 fixes the multiple.

Thus the functions Fₗ(v) given by p ↦ Pₗ(v·p), divided by their
common L²(σ) norm, satisfy

    ⟨Fₗ(v), Fₗ(w)⟩ = Pₗ(v·w).

This gives the claimed positivity for J by summing the features
over each base and weighting the separate degrees by √λₗ.

For a unit-speed great circle v(t) the norm squared of the second
derivative of Fₗ(v(t)) is the fourth derivative of Pₗ(cos t) at
zero. This follows by differentiating the inner product in the two
parameters twice each. It is

    Pₗ′(1) + 3 Pₗ″(1)
      = l(l+1)/2 + 3(l−1)l(l+1)(l+2)/8 ≤ l⁴

for the four degrees in use. The derivatives follow by expanding
Rodrigues' formula at 1. Cauchy–Schwarz bounds the second derivative
of Pₗ(v(t)·w) by l². Varying one mark angle rotates two vectors
while the other base stays fixed. Thus either pure second derivative
of 2 J(x,y) has absolute value at most 12 Σₗ λₗ l² < 1.

## 7. The finite certificate

[weights.txt](weights.txt) has three rows, all divided by W = 10¹¹.

1. The four λₗ, in order 4,10,14,26.
2. Values of G at knots 0 through 120 out of 240 equal steps across
   a quarter. Reflect about knot 120.
3. Values of Φ at knots 0 through 119. All later values are zero.

Interpolate linearly in angle between knots. Write Δ = π/480 for
the knot spacing. [check.py](check.py) uses the integer enclosures
of [enclosures.py](../enclosures.py). No floating-point LP result
is used in the verification.

### Quarter check

At the knots maximize (2)'s left side by a longest path computation.
At an internal endpoint j, let qⱼ be the best sum ending at that
mark before adding its own G. Start with f(jΔ) or extend a path
from some i with 0 < i < j, adding

    G(iΔ) + f((j−i)Δ) − Φ((j−i)Δ).

At j = 240 omit the Φ term since the last endpoint is a mate.
Then q₂₄₀ − 1/3 bounds the left side since f(π/2) = 1/3. The code
rounds f upwards. Repeated marks or marks at endpoints never
improve this optimum. They can be removed since G ≤ 0, Φ ≥ 0,
and a gap of length zero contributes zero f.

For arbitrary marks, add one common uniform offset in [0,1) to
their positions measured in steps, then take floors. This preserves
the order, fixes both endpoints, and rounds each position and
each gap to adjacent integers with its original mean. Thus the
expectations of G and Φ are exact. For f the interpolation error
is at most Δ²/120 per gap since

    |f″(u)| = sin(u/2) / (2π(1+cos²(u/2))^(3/2)) ≤ 1/15

on [0,π/2]. This is at most ε by the checker. The rounded list is
evaluated with its original indexing before removing any repetitions.
This proves (2).

### Contact check

Check (5) with both x and y multiples of h = Δ/6. By symmetry this
takes 721·722/2 pairs. The code expands each Pₗ by Rodrigues' formula.
To sum the even powers over (4), use nine for the constant term
and, for degree 2j > 0, use

    (1+uⱼ(x))(1+uⱼ(y)) − 1,      uⱼ(t) = cos(t)^(2j) + sin(t)^(2j).

Each factor is positive, so choosing the interval ends according
to the coefficient sign suffices.

To evaluate Φ at δ = acos(cos x cos y), the verifier interpolates
the tabulated values against 1−cos δ instead of δ. For this calculation
it uses lower cosine bounds with error less than 10⁻²⁰, and rounds
the product down at precision 10⁻³⁰. The resulting interpolant in
the new variable has slope bounded by 1/100, including its constant
extension by zero. At fixed δ, interpolate between the two corresponding
coarse knots with the **angular** interpolation weights. The value
of Φ there is exact. The new argument obtained with these weights
differs from 1−cos δ by at most Δ²/8 plus the knot rounding error.
Thus the error for this evaluation of Φ, including argument rounding,
is at most Δ²/800 + 10⁻¹⁵. This covers δ ≥ π/4 as well, by the zero
extension.

The mesh upper bound before that error is 641,181,369 in units of
1/W. For the remaining interpolation in x,y, use independent unbiased
roundings to adjacent fine knots. The G terms are linear between fine
knots. The two successive interpolations in 2 J cost at most h²/4
in total by §6. The map (x,y) ↦ δ is 1-Lipschitz in Euclidean distance,
since

    sin² x cos² y + cos² x sin² y ≤ 1 − cos² x cos² y.

Continuity takes care of the origin. The expected displacement is at
most h/√2 by the sum of the two variances. The verifier bounds the
slope of Φ in radians by 43/10000. Thus the full addition required is

    h²/4 + (43/10000) h/√2 + Δ²/800 + 10⁻¹⁵ ≤ 380000/W.

This proves (5) with the stated P₀ and finishes the verification.

## Finding new weights

The small margin makes the choice of constants relevant. At the
coarse knots treat G, Φ, λ and the prefix bounds qⱼ as variables of
a linear program. Impose each transition of the quarter check as an
inequality, and constrain (5) at all pairs of coarse knots, interpolating
Φ linearly at the required angle. Minimize

    60 (q₂₄₀ − 1/3) + 10 D + 45 P₀.

One can add constraints for pairs without contact if needed. The
discovery calculation used floating point. The saved integers are
sufficient to verify the theorem independently of how they were found.
The estimate can also be evaluated on a partial family by bounding E
from above. A larger task is to exploit unequal multiplicities to
make the cost depend directly on the number of distinct rays.
