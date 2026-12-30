# Two winners are necessary, with a sharp angular bound

Take distinct real rays in dimension three with a list of required
orthogonal triples. Impose at most one 1 per perpendicular pair and
exactly one per required triple. Call two bases **in contact** when
they are disjoint and a ray of one is perpendicular to a ray of the
other. Such a pair of rays is unique by the common perpendicular
argument of [036](../frame-average/036-ten-bases-always-colour.md).

**Combinatorial theorem.** Order the rays by any strict strength and
call the strongest ray in each required base its winner. If the
system is uncolourable then **two disjoint bases have perpendicular
winners**. This includes arbitrary multiplicities of shared rays.

**Proof.** Process the set of winners from **weakest to strongest**,
selecting a winner unless it has an already selected neighbour.
Suppose a base B ends unhit. Its winner y was refused by a weaker
winner x of some base A. Thus y is outside A, and x is outside B
since B was missed. If A and B have a ray z in common then y is
perpendicular to x and z, putting y in A. This is impossible.
Hence the two bases are disjoint.

Conversely, a colouring yields an order with no such pair by putting
its ones above all its zeros. So any successful order suffices.

The proof works also if one fixes a ray v to one, discards the
bases containing it, and excludes its neighbours from winning.
Rank these neighbours last. Each remaining base has at least two
eligible rays, and the same algorithm gives a colouring with v = 1
unless two disjoint remaining bases have perpendicular winners.

## The angular price of a contact

Let p be uniform on the sphere and use strength |p·x| with unit
representatives. Ignore ties of measure zero. In a contact between
bases A and B by rays x and y, let α be the angle from y to the
nearer mate of x in A. Let β be the angle from x to the nearer mate
of y in B. Both lie in (0,π/4]. Use the constants

    q = π/4,    f(t) = 2 asin(sin(t/2)/√2)/π,
    A₀ = 2 f(q) − f(2q) = 0.0155523867…,
    u = tan(q/2) = √2−1,    c = (1+u²)/2,
    g = −f″(q) = sin(q/2)/(2π (1+cos²(q/2))^(3/2)),
    K = (g + c² u / (π (2+u²)^(3/2)))/4 = 0.0095683455….

**Angular theorem.** With all three rays eligible in each base,

    Pr[x wins A and y wins B] ≤ 2 A₀ − K (cos² 2α + cos² 2β).    (1)

Both constants are sharp in order. With 2 A₀ fixed, even an
arbitrarily small increase in K fails near α = β = q. The general
two-angle inequality uses short interval checks below.

For example, write N for the number of contacts between bases, and
D for the sum of the two squared cosines in (1) over those contacts.
The combinatorial theorem gives the necessary condition

    1 ≤ 2 A₀ N − K D.                                          (2)

Thus N ≥ 33. At N = 33 one needs D < 2.766. To use the formula in
the units of [040b](../turn-count/040b-turns-and-the-fourth-harmonic.md),
the two ends of an ordinary private-private contact charged separately
by the single-blocker estimate can instead be charged **together**
at most 311048 − 95683(Fₓ+Fᵧ). This requires keeping the condition
that both ends win. One must not deduct the same loss again from an
estimate already using the union of several blockers at an end.

## 1. Subtracting the parts where only one wins

First count x winning A but weaker than y, without requiring y to
win B. The gap calculation of 036 for one mark gives exactly

    L(α) = f(α) + f(π/2−α) − f(π/2).

Similarly the other direction gives L(β). Write d = q−α, e = q−β,
interchanging the bases so d ≥ e. Then

    2 A₀ − L(α) − L(β) ≥ g(d²+e²).                            (3)

Indeed −f″ is convex on [0,π/2]. Setting s = sin(t/2), its second
derivative is

    s(14−14s²−4s⁴)/(8π (2−s²)^(7/2)) ≥ 0.

Pair the second derivatives at q±t and integrate twice.

For a sharper estimate subtract the part where x wins A, y is
stronger, but a mate of y wins B. This gives another loss of
second order, comparable with (3), even very near the optimum.

## 2. Four triangles in a projective chart

Use x and y as the first two coordinate axes. Fold to the hemisphere
with positive second component. In the case where y is stronger,
divide the coordinates by that component and take absolute values,
giving

    (1−t, 1, w),      0 ≤ t ≤ 1,   w ≥ 0.

For each of the four sign patterns of the first and third components,
the spherical probability element is

    dw dt / (2π (1+(1−t)²+w²)^(3/2)).

This is the Jacobian of radial projection onto the unit sphere,
with both antipodal choices included. In A the two mate strengths
in these units are

    cos θ + w sin θ,     |sin θ − w cos θ|,

where θ is one of q±d. In B the corresponding two are

    (1−t) cos φ + w sin φ,     |(1−t) sin φ − w cos φ|,

where φ is one of q±e. The sign of the third coordinate chooses
which θ occurs. The relative sign of the first and third chooses
φ, so all four combinations occur with the density displayed.

Put

    a = tan(θ/2),      b = tan(φ/2).

For x to win we need w ≤ a ≤ 1 by the first mate. Thus the second
mate in B cannot beat y. The region to subtract satisfies

    t ≤ (a−w) sin θ,
    t ≤ 1−sin θ + w cos θ,
    t ≤ (w−b) tan φ.                                             (4)

These inequalities also suffice in the first quadrant. The first
bounds t by one and controls the other sign in the absolute value
for A, since w ≤ 1. In particular there is no loss unless a > b.

When a > b let Δ = a−b. Use the triangle with vertices (w,t)

    (b,0),    (a,0),    (z,h),     z = b+h cot φ,    h = Δ R,

where R is the smaller of the two bounds

    R₁ = sin θ sin φ / (sin φ + sin θ cos φ),
    R₂ = (1−sin θ + b cos θ) / (Δ (1−cos θ cot φ)).

Omit R₂ if its denominator is nonpositive. Substitution at the
vertices proves (4) throughout the triangle. Its area is Δh/2.
The mean of 1+(1−t)²+w² for area measure on the triangle is

    M = 2 + (h²−4h + a²+b²+z²+ab+az+bz)/6.

This follows by integrating the three barycentric coordinates.
By convexity of the inverse three-halves power, the probability
to subtract is at least

    Δ² R / (4π M^(3/2)).                                       (5)

Now also subtract the losses when x is stronger by interchanging
θ and φ. For each of the four sign choices use the larger angle
as θ and the smaller as φ. Exactly one orientation then contributes,
with zero understood at equal angles. The four ordered choices are

    (q+d,q−e),   (q+e,q−d),   (q+d,q+e),   (q−e,q−d).

## 3. A compact inequality and the sharp constant

Suppose d > 0 and put r = e/d. Write sinc(t) = sin(t)/t, with
value one at zero. For each choice above write θ = q+i d and
φ = q+j d and use

    L = Δ/d = (i−j) sinc((i−j)d/2)/(2 cos(θ/2) cos(φ/2)).

This L is local to the formula and distinct from the probability
L(α) in §1. Dividing by d², the required inequality from (3)
and (5) is precisely

    W(d,r) = g(1+r²) − 4K (sinc²(2d) + r² sinc²(2rd))
             + Σ L² R / (4π M^(3/2))  ≥ 0.                      (6)

At d = 0 each summand has L = c(i−j), R = u, M = 2+u².
The sum of (i−j)² is 4(1+r²). Thus W(0,r) = 0 by the definition
of K.

For clarity, the derivative with respect to d at zero also vanishes.
Near zero R = R₁. For i ≠ j, the logarithmic derivative of the
summand at zero is

    u(i+j) + u(√2 i+2j) − cu (u i+(3−u)j)/(2+u²).

The three terms come respectively from L², R and M^(−3/2).
The coefficients of i and j agree since 3−2u = 2+u² and c = 2−√2.
Thus the derivatives for (i,j) and (−j,−i) cancel. When i = j
the summand vanishes identically.

This also gives sharpness. For d = e = 0 there is no subtraction
in §2, giving equality at 2 A₀. As d tends to zero with e = 0,
the second side in (4) is slack, so the four triangles give the
**entire** subtraction. Their densities converge uniformly to the
constant at (u,0), so (5) is exact to second order. Taylor expansion
gives the same for (3). The ratio of the loss from 2 A₀ to the sum
of the squared cosines in (1) therefore tends to K. The bases here
exist by rotating the mates of x and y independently around those
axes.

## 4. Checking (6)

Run both programs with standard Python and assertions enabled.

    python3 -B check.py
    python3 -B local.py

* [check.py](check.py) covers q/8 ≤ d ≤ q. It subdivides the
  square of (d/q,r), leaving d ≤ q/8 for the other check. Use
  g ≥ 0.024135 and K ≤ 0.00956835. Sinc is decreasing on [0,π/2],
  and sinc(t) ≥ 1−t²/6. Cosines at dyadic multiples of π/4 are
  bounded by half-angle identities and integer square roots. The
  code uses scale 2⁶⁴, rounding every lower bound down and every
  upper bound up.
* In the function `wedge`, use the lower angles for sin θ and
  sin φ, and the upper bound on cos φ for the denominator in
  1/R₁ = 1/sin θ + cos φ/sin φ. For R₂ use the equivalent
  denominator Δ(1−cos θ cos φ/sin φ) with an upper bound on Δ
  and a lower bound on the subtracted fraction. Bound z above
  using R₁, also using z ≤ a. The part h²−4h in M is decreasing
  for 0 ≤ h ≤ 1. This gives a lower bound on (5) divided by d²
  without dividing by the deviation itself. In all, 974 boxes
  suffice, with largest subdivision depth seven.
* [local.py](local.py) covers 0 ≤ d ≤ q/8. It verifies the slack
  of the second side in (4) at the apex computed with R₁ and a
  positive lower bound on the **second derivative** of W in d.
  The two vanishing conditions in §3 then prove (6). The class
  `Jet` stores intervals for a function, its first derivative and
  half its second derivative. Products use convolution. Division
  and square root solve the corresponding product identities. All
  starting angles are affine in d. For sinc at |t| ≤ 1/5 the series
  through t¹⁴ with error 10⁻¹⁶ suffices even after two derivatives
  in d, since the argument slope is at most two and the tail is
  bounded by twice its first absolute term. There are 34 final
  boxes, of depth at most three.

The shared [interval routines](../enclosures.py) check the starting
constants. No ray graphs or colourings are enumerated.

## A quick consequence using the fourth harmonic

For T required bases the fourth-harmonic sum J in
[040b](../turn-count/040b-turns-and-the-fourth-harmonic.md)
is at most 21/4 per ordered pair. For a contact it is at most
−77/32 + (245/64)(Fₓ+Fᵧ). The total is nonnegative, so

    D ≥ 2N − (24/35) T².

Combining with (2) gives

    1 ≤ 2(A₀−K)N + (24/35) K T².

Even putting N = T(T−1)/2 proves that nine bases always colour.
For ten bases the stronger [036](../frame-average/036-ten-bases-always-colour.md)
uses the angular spacing of several marks at each ray.
