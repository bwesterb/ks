# Every colouring from the direction of one pole

Paint a sphere in alternating black and white latitude bands.
The painting is symmetric about the equator. Once the number of
bands is fixed, the only choice is the direction p of the north
pole. A line through the centre sees one colour at its two ends.

**Theorem.** For any finite set X of distinct real rays in
dimension three, use the rule

    x is black  ⇔  cos(2k θₓ) > 0,       θₓ = arccos(p · x)

with unit representatives. For **every sufficiently large integer
k**, varying p produces **every binary labelling** of X. The same
k works for all labellings, with no ties. One may even restrict p
to an arbitrarily small prescribed open patch, with the threshold
on k depending on that patch.

At k = 1 this is the usual open 45° cap on projective directions.
At k > 1 the boundaries are spaced π/(2k) apart in colatitude,
with half a band at each pole. Replacing x by −x replaces θₓ by
π−θₓ and preserves its colour.

The following version builds in all perpendicular pairs. **Keep
each black ray that has no black perpendicular neighbour.** As p
varies the kept sets are exactly all independent sets. Indeed
the kept set is always independent and every independent set
already occurs as the full black set. Retain the poles for which
every required basis is hit. The result is exactly all 010
colourings, including all choices at rays in no required basis.

## 1. Why the angles are independent at high frequency

Fix one orientation of each ray. On the sphere minus the finitely
many points ±x, the functions θₓ are real analytic. **No nonzero
real linear combination is constant on an open patch.** Otherwise
it is constant throughout that connected punctured sphere. Near
a puncture x₀ its own angle is distance to x₀ and all other terms
are smooth there. Restrict to a great circle parametrised by
signed arclength t through x₀. The term in question is |t| near
zero, so its coefficient must vanish. Repeat for each x₀.

Here is a short way to finish using only finitely many frequencies.
Let n = |X| ≥ 1 and prescribe signs εₓ = ±1. Put m = 8n² and form
the nonnegative trigonometric polynomial

    F(t) = ∏ₓ ((1 + εₓ cos tₓ)/2)ᵐ.

Unless the whole sign word is correct, F ≤ 2⁻ᵐ. But its constant
Fourier coefficient is

    (binom(2m,m) / 4ᵐ)ⁿ ≥ (2m+1)⁻ⁿ > 2⁻ᵐ.

The first estimate uses the largest binomial coefficient, and
16n²+1 < 2^(8n) for n ≥ 1.

Consider the finitely many nonzero integer vectors h with each
|hₓ| ≤ m. In the prescribed patch choose a point at which all the
functions h · θ have nonzero gradient. Each such condition is
open dense by the preceding argument. Take a short great-circle
arc through this point in a direction on which all the derivatives
are nonzero. Shorten it to a closed interval of positive length
on which each derivative stays bounded away from zero.

On this one fixed arc the mean of F(2k θ) tends to its constant
coefficient. Indeed, for each nonconstant term, write φ = h · θ.
Integration by parts in arclength gives

    ∫ exp(2ikφ) dt
      = [exp(2ikφ)/(2ikφ′)] + ∫ exp(2ikφ) φ″/(2ik(φ′)²) dt
      = O(1/k).

The mean therefore exceeds 2⁻ᵐ for all sufficiently large k.
Some point has the required strict signs. The arc was chosen
independently of the signs, and there are finitely many words.
Thus **one fixed short arc of possible poles suffices**.

## 2. What the representation costs

A direction that works with strict signs has an open neighbourhood
that works. The theorem supplies a geometric parameter for a full
search, but the parameter can have very many regions. In fact
this difficulty is unavoidable for a fixed band rule.

For each x there are 2k boundary circles in the sphere of poles.
An arrangement of L circles has at most L²−L+2 open regions for
L ≥ 1. The first circle cuts the sphere in two and each new circle
meets each old circle at most twice, with coincidences discarded.
The result holds for the rule with perpendicular neighbours too,
since its output is constant on each region. Thus with strict
signs we can get at most

    (2kn)² − 2kn + 2

different outputs. For t generic disjoint orthogonal bases, with
no perpendicularities between bases, n = 3t and there are 3ᵗ
colourings. Even producing just those requires k of order at
least 3^(t/2)/t. For the raw rule producing all binary words the
same estimate applies with 2ⁿ in place of 3ᵗ.

There is also a simple obstruction to automatic pair safety in
a rule depending only on the angle to one pole. If it selects
a ray at projective distance α ≥ 45°, choose perpendicular unit
axes x,y and a pole with coordinates

    (cos α, cos α, √(1 − 2 cos² α))

in a frame starting with x,y. Both rays are then selected.
Consequently any such rule safe for **every** pole on even one
perpendicular pair can select only inside the open 45° cap.

For example take three coplanar rays at 0°, 60°, 120° and, for
each, include its in-plane perpendicular and the common plane
normal. Selecting the first three rays gives a 010 colouring.
No pole puts them in the open 45° cap. Even the rule of taking
a closest ray in each basis, allowing ties, fails to give this
colouring. The projected pole in the plane would have to be
nonzero and within 45° of all three lines. Their shortest
containing interval on the circle of length 180° has length 120°.

The bands show exactly where one can recover universality. Since
they can encode even the invalid words, their existence alone
gives no new lower bound on the number of rays.
