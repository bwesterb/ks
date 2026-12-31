# A choice between ten independent rays and forty maximum selections

**Theorem.** Take an uncolourable family of bases on 30 distinct
real rays, imposing every perpendicular pair. Either at least ten
rays are mutually nonorthogonal, or all the following hold.

* More than **80.0886%** of directions select nine rays by
  the open 45° caps.
* There are at least **40 different** nine-ray selections
  obtainable by caps. Every ray occurs in at least five of
  these. Every pair can be omitted in at least eleven.
* **Any five test directions can be rotated together** so that
  each selects nine. In particular two reference bases sharing
  an axis, with any prescribed relative turn, can have this
  property. Each of the two frames then partitions the thirty
  rays into three independent nines and three unlabelled rays.
  The two partitions have a common nine.
* At least forty pairs of maximum selections occur at
  separation below asin(1/3)/2 ≈ 9.736°. In each such pair
  all blockers of every changed ray in the opposite selection
  lie in an arc shorter than 60°.

This is conditional. It leaves open whether every set of thirty
real rays has ten mutually nonorthogonal members. The 80% and
rotation statements themselves hold for **any thirty occurrences**
with no ten in a cap. No uncolourability hypothesis is needed
for these two statements.

## 1. Weighted selections

Give each ray a positive integer weight wₓ. Let W = Σ wₓ and
R = Σ wₓ². Suppose M is an integer upper bound for the weight
of an independent set in the perpendicularity graph, with

    0 < d = M − Wρ < 1,           ρ = 1−1/√2.

A generic pole p selects the rays with |p·x| > 1/√2. Write Y for
their total weight. Since E Y = Wρ, M is attained by some cap.
For the area computations it suffices to assume Y ≤ M.

For turning area into counts, use the independent-set hypothesis
and assume uncolourability of the listed bases. Every selection
of weight M is maximal by positivity. Each omitted ray has a
perpendicular selected blocker. In particular, as some basis
is missed, all three of its rays are blocked. The selection
region is the whole intersection of the selected caps. It is
connected in the projective plane by [038b §1](038b-touching-islands.md).
The three blockers confine it to a single sector of one missed
basis and give the same area bound F = 0.020529465 by
[038](038-sharp-island-area.md). Call each such region a maximum
island. **Several failures are allowed.** The angular separation
argument in [038d §1](038d-separated-islands.md) and the whole
expansion argument in [039c](039c-expanding-islands.md) apply
unchanged.

## 2. A lower bound for maximum area

Use the middle lens polynomial of [039d](039d-thirty-four-rays.md),
writing q₂ and q₄ here for the coefficients of P₂ and P₄ by
**degree**. Keep the two nonnegative squared norms from these
degrees in (4) there. With the unit feature vectors Φₗ of
[039 §2](039-harmonic-overlap.md) put

    V = W²(q₀−ρ²) + R(ρ−Q(1)),
    Bₗ = √qₗ Σₓ wₓ Φₗ(x),
    Var Y ≥ V + ‖B₂‖² + ‖B₄‖².

For k the minimum value of Y choose a pole attaining k.
The following polynomial is at least 1/30 off the cap and
at least 1/30−1/2 inside it.

    −(5/21)P₂(t) − (8/35)P₄(t) = 1/30 + t²(1/2−t²).

Sum over the list with t = p·x. Taking the scalar product
with the weighted features at p and using Cauchy gives

    Var Y ≥ V + (W/30−k/2)₊² / L,
    L = (5/21)²/q₂ + (8/35)²/q₄.

Write Z = M−Y. It is an integer between 0 and M−k, with
mean d. Thus

    Pr(Y=M) = 1−d + E (Z−1)₊,
    (M−k) E (Z−1)₊ ≥ E Z(Z−1) = Var Y − d(1−d).

Take the minimum of the resulting area bound over k = 0,…,M−1.
For n distinct rays use R ≥ 3W−2n, from w² ≥ 3w−2. Here is the
result, with strict area bounds in millionths.

| W | M | n at most | area above | maximum islands ≥ |
|---:|---:|---:|---:|---:|
|29|9|29|495762|25|
|30|9|30|800886|40|
|30|9|29|804814|40|
|30|9|28|808452|40|
|30|9|27|812089|40|
|33|10|30|682930|34|
|36|11|30|567266|28|

## 3. Five poles at once

Use W = 30 and M = 9. There is less than 0.199114 area with a
nonmaximum selection. Under a uniform random rotation each of
five test poles has failure probability below 0.199114. By the
union bound all five are maximum with probability **above
0.00443**. Orthogonal poles always give disjoint selections,
since no ray can have two squared coordinates above one half.

For any two maximum selections S and T the perpendicularities
between S∖T and T∖S admit a matching **with multiplicities**
saturating both sides. Indeed for any subset of the first side
the weight of its neighbours in the second is at least its own
weight. Otherwise replacing those neighbours in T by this subset
improves T. Apply Hall's theorem on replacing each ray by as many
copies as its weight. Both sides have equal total weight.
In particular the linked partitions in the theorem must have
perfect matchings between each pair of colour classes within
each frame.

A fixed ray is selected with probability ρ. Thus more than
ρ−0.199114 area is maximum and selects that ray. More than
0.800886−2ρ area is maximum and omits any given pair. Dividing
by F and rounding up gives the counts five and eleven respectively.

Applying 039c to the maximum islands gives the following lower
bounds. Join two selections if the infimum of angular distances
between their islands is strictly below the indicated distance.
The last column counts vertices of a largest component.

| Distance | Close pairs | Vertex cover | Component |
|---:|---:|---:|---:|
|4°|26|4|3|
|asin(1/3)/2|40|15|13|
|15°|45|22|20|
|30°|76|30|15|

## 4. Simultaneous maxima for two sets of weights

Let the weights above be **one on each of thirty covered rays**
and keep the hypothesis of no independent ten. Also count the
selection with the incidence weights r(x). It gets weight T−1
on the one-failure islands of [039b](039b-more-bases.md).
Intersecting the two events gives the bounds below. Every
selection in this intersection has size nine and

    Σ_{selected x} (r(x)−1) = T−10.

| T | Area in millionths above | Different selections ≥ |
|---:|---:|---:|
|12|375760|19|
|13|263363|13|
|14|152139|8|
|15|41784|3|

For example at T = 12 the area exceeds a third, so among the
three axes of some frame at least two simultaneously satisfy
both requirements. These give disjoint nines, each hitting
eleven bases. If all r(x) ≤ 2 then each contains exactly two
shared rays.

All these implications can be used as necessary graph conditions
whenever the maximum independent weight has been bounded.
For the arithmetic run `python3 -B maxima.py` here. It reuses
the exact lens and expansion checks of 039 and 039c. The last
table adds 800886 to each appropriate entry in the first column
of 039b and subtracts a million.
