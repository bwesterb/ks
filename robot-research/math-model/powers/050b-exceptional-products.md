# What failure of equal products costs

Use real rays in dimension three and **any** orthonormal frame.
An interior x has no zero coordinate. For every perpendicular
pair x,y of interiors write the absolute coordinate products
|xᵢyᵢ| in increasing order and divide by the largest. Since the
three signed terms sum to zero, we obtain

    a, 1−a, 1,           0 < a ≤ 1/2.

Call a the **split**. An exception has a < 1/2. Count the distinct
exceptional values as a₁,…,aₖ. This includes pairs outside bases.

**Theorem.** For an uncolourable system on at most 31 rays in
this frame, either it is the actual Conway–Kochen 31 in its
standard frame up to signed permutation, or there are exceptions
and an integer relation

    ∏ⱼ aⱼ^pⱼ (1−aⱼ)^qⱼ = 2^s,         s + Σⱼ(pⱼ+qⱼ) ≠ 0.        (1)

Thus the relation must **fail when all splits are set to 1/2**.
It holds among the actual numbers. There is a test producing such
a relation by integer row reduction, using only coordinate signs,
zeroes, edge incidences and the ordering of the products. In fact
one may keep the two smaller positions in arbitrary order if one
retains separate coefficients per edge.

**Further theorem at minimum cardinality.** Fix the splits, with
their positions, and the coordinate signs and zeroes of each ray.
Then there is **no further freedom** in any coordinate ratio.
Every absolute ratio of two nonzero coordinates on a ray is a
product of rational powers of

    2, a₁, 1−a₁, …, aₖ, 1−aₖ.                                    (2)

The full-rank assertion behind this conclusion applies at every
frame, whether or not its axes occur. It uses no numerical order
bound.

In particular for a hypothetical **minimum of at most 30 rays**,
the following apply in every frame.

* k ≥ 1 and the multiplicative rank of the absolute coordinate
  ratios is at most 2k. Thus a rank of r requires at least
  ⌈r/2⌉ different exceptional split values.
* The transcendence degree of the coordinate field is at most
  k−1. With **one distinct exceptional value**, even if repeated
  many times, all coordinate ratios are algebraic. For fixed
  combinatorial data as above there are at most **two** possible
  split values, hence at most two placements. In particular a
  continuous motion with just one exceptional value is impossible.
* At an actual basis the aⱼ belong to the intrinsic squared-cosine
  field F. When the interior graph is connected and has an odd
  cycle, the split values alone **generate F**.

The argument does not bound k from above. Failing the equal-products
test in a particular frame is common even for Conway–Kochen itself.
The requirement for a smaller set is that (1) be unavoidable **in
every frame**.

## 1. The integer matrix

Fix one nonzero entry on each ray to have absolute value one.
For each nonzero coordinate introduce its base-two logarithm
of absolute value L(x,i), omitting the fixed zero logarithms.
There are d = 2m+p columns for m interiors and p non-axis
plane rays. A perpendicular pair has zero, two or three nonzero
coordinate products. For zero do nothing. Otherwise choose a
position h of maximum absolute product. For each other nonzero
position i insert the equation

    L(x,i) − L(x,h) + L(y,i) − L(y,h) = log₂ b,                    (3)

where b is the magnitude in position i divided by that in position
h. In a two-term pair b = 1. With three terms the two values
of b are a and 1−a. The largest term is the one with opposite
sign, so even without magnitudes h is determined in this case.

Write the matrix as M. Keeping signs and zeroes fixed, any solution
of (3) gives all the original perpendicularities. The same is true
if the two ratios in any three-term pair are replaced by any
positive numbers summing to one, and the modified system is
solved. This statement concerns the given edges. Additional edges
or coincident labels do not invalidate it.

## 2. Testing the uniform split

Replace both right sides on **every** three-term pair by −1,
leaving the other right sides zero. Call this new vector c.
If ML = c is consistent, it has a rational solution. Exponentiate
with original signs and supports. All ratios are rational powers
of two. If the image were colourable, the colouring would pull
back, since no perpendicular pair can coalesce. Hence the image
is uncolourable. By [050](050-powers-of-two.md) on at most 31 rays
this forces exactly the standard Conway–Kochen set in the chosen
frame and no coincidences.

For the equality assertion, [splits.py](splits.py) verifies that
**all 71 edges** of that graph are indispensable, dropping the
positive requirement of any base containing the deleted edge.
If the original graph omitted one of these edges it too would
colour. Hence it is the full Conway–Kochen graph. By the rigid
thirteen-ray part and subsequent reconstruction in
[035](../one-generator/035-reconstructing-from-one-ray.md), the
original placement is congruent with labels fixed. The three
axis labels are unchanged because the coordinate supports were
preserved. The congruence fixes the three axis lines, giving
only sign changes. Thus the original placement itself had no
exception. For the strict lower bound of 31 only 050 is needed.

In every other case integer elimination gives a vector w with

    wᵀM = 0,                 wᵀc ≠ 0.

Apply w to the true right sides. Sum its coefficients on ratios
aⱼ and 1−aⱼ to get pⱼ and qⱼ respectively. Let s be the sum of
its coefficients on the original ratios 1/2. Then

    Σⱼ (pⱼ log₂ aⱼ + qⱼ log₂(1−aⱼ)) − s = 0,
    −wᵀc = s + Σⱼ(pⱼ+qⱼ).

This is exactly (1). In particular no relation arising just from
the equal terms could suffice. A certificate can be chosen on at
most rank(M)+1 rows, by taking a row basis and one inconsistent
equation.

**Quantitative variant.** Put P = Σⱼ(|pⱼ|+|qⱼ|), which is positive.
Subtract the uniform right sides and bound by the largest absolute
change. Since log₂(2−2a) ≤ −log₂(2a) for 0 < a ≤ 1/2,

    min aⱼ ≤ (1/2) · 2^(−|wᵀc|/P).                                 (4)

Thus a short certificate can rule out all nearly equal products
on a given pattern. One can use the sum of absolute coefficients
on all three-term rows as a weaker denominator without knowing
which splits are exceptional or equal.

## 3. The homogeneous system cannot move a minimum

Suppose MH = 0. For a real parameter t multiply every nonzero
entry xᵢ by 2^(t H(x,i)). In each perpendicular pair the products
are multiplied by a common factor. Thus all perpendicularities
persist. The rays have limits in both directions t → ±∞,
obtained by retaining just the maximum or minimum weights on each
support. The limits still preserve every perpendicularity by
continuity, after separately normalising the representatives.
A collision at either limit would give a smaller KS set.

Every ray has degree at least three, since each must belong to
a base and a degree-two ray could be restored from its two mates.
If an interior x has unequal weights, replace H by −H if
necessary so one position i is its **unique maximum**. At most
one neighbour of x can have coordinate i zero, since there is
just one line perpendicular to both x and that axis. Choose two
different neighbours y,z with coordinate i nonzero.

On the support of y the weights H(y,j) are a common constant
minus H(x,j). This uses that x has full support. Thus i is the
unique **minimum** on y. The same holds for z. At t → −∞ both
collapse onto axis i, impossible. In particular we did not need
that axis to be a ray of the original set.

So all interior weights are constant. Every non-axis plane ray
has an interior neighbour, since among plane rays and axes it
can meet only its plane mate and the omitted axis. Its two weights
are therefore equal by (3). The fixed logarithms make all these
constants zero. Thus **M has full column rank**.

Take any nonsingular d-row submatrix with absolute determinant
Δ. Inversion proves (2), even with a common denominator Δ for
all exponents. Each row has Euclidean norm at most two, giving
Δ ≤ 2^d by the determinant bound. This uniform bound can be
loose. The actual integer matrix gives much better denominators.

## 4. The number of independent parameters

The Q-span of the logarithms in (2) has dimension at most 2k by
(1). Also (1) is a nontrivial algebraic relation after clearing
denominators, since the candidate identity fails at 1/2. All
coordinates up to scale are algebraic over the field of the k
splits, giving the asserted transcendence bound.

For k = 1 the equation is a^p (1−a)^q = 2^s. At least one of
p,q is nonzero. Its logarithmic derivative on (0,1/2) is

    (p − (p+q)a) / (a(1−a)),

with at most one zero. Thus at most two choices remain for a.
Full rank determines the logarithms for each. There are finitely
many choices for zeroes, signs, edges, the exceptional positions
and their order at any fixed size. This gives finiteness even if
those choices are allowed to change in the proposed motion.

At an actual basis use unit representatives. Write A ≥ B ≥ C
for the three product magnitudes on an interior edge, so A = B+C.
All their squares lie in F by multiplication of squared cosines.
Therefore

    a = C/A = (A²+C²−B²)/(2A²) ∈ F.

**Connected case.** If the graph on the interiors is connected
and has an odd cycle, the squared-cosine field is exactly

    F = ℚ(a₁,…,aₖ)

in an actual basis of a ray-critical system. This last assertion
does not require minimum size. For each fixed pair of coordinate
positions i,j, use the signed ratios tₓ = xᵢ/xⱼ. Equation (3)
with signs restored gives tₓtᵧ in the split field on each interior
edge. Alternate multiplication and division around the odd cycle
to obtain a square tₓ² there. Propagate along paths to get
tₓtᵧ for every pair of interiors, including x = y. A non-axis
plane ray has an interior neighbour, so its one ratio is the
negative reciprocal of that neighbour's ratio in the same two
positions. Thus the product assertion extends to any two rays
having both positions. Expand the squared dot product divided
by the two squared norms. If supports overlap, scale both
vectors to have value one in a common nonzero position. Every
term is determined by the products and squares just obtained.
Disjoint supports give zero. This proves the reverse inclusion.

## 5. Exact controls

Run with assertions enabled in this folder

    python3 -B splits.py

The checker uses the integer coordinates of
[Conway–Kochen](../../experiments/local-minimality/ck31.txt).
It deletes each edge in turn, checks colourability, then tests
all seventeen choices of base. Products in each frame are
rational because the normalising squared lengths are integers.
The code checks full rank and each reported multiplicative
relation exactly.

| Columns | Interior edges | Unequal edges | Distinct exceptional splits | Bases |
|---:|---:|---:|---:|---:|
| 40 | 8 | 0 | 0 | 1 |
| 44 | 14 | 8 | 2 | 1 |
| 44 | 17 | 12 | 2 | 2 |
| 47 | 28 | 24 | 7 | 4 |
| 47 | 28 | 28 | 6 | 4 |
| 48 | 26 | 26 | 4 | 1 |
| 48 | 30 | 28 | 7 | 4 |

For the frame on zero-based rows 0,10,20 a short obstruction is
(1/4)⁻¹(1/2)² = 1. Substituting 1/2 for the split 1/4 gives
1/2 instead. In this example (4) with P = 1 forces a split at
most 1/4. The calculation illustrates why one must search across
frames before inferring anything from the failure in just one.
