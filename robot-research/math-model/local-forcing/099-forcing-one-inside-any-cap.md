# Forcing a ray to be 1 inside an arbitrarily small cap

Fix a ray p in real dimension three and any radius ρ > 0.
A mark is a ray we intend to select. All perpendicularities
are imposed and a required basis asks for exactly one 1.

**Hand theorem.** There is a finite family with marks inside
the open cap of radius ρ about p, including p itself, such that

* selecting precisely the marks is a colouring,
* **every colouring selects p**, and
* every geometric basis, even if not originally required,
  contains exactly one mark.

As ρ tends to zero the minimum number of rays is of order
**1/ρ²**, and so is the minimum number of required bases.
The construction can be rotated about p to attach it to any
finite configuration without new perpendicularities between
new rays and old rays other than p.

Thus requiring a ray to be 1 can be simulated by ordinary
bases while disturbing the selected directions by as little
as desired. See [099a](099a-a-largest-island.md) for a case
where even the *exact* optimum area of an island survives.

## 1. A local implication

Choose orthogonal unit vectors a,b perpendicular to the
unit representative p. Require

    (p,a,b),       (p,(a+b)/√2,(a−b)/√2).

Suppose p gets 0. Write e for the selected member of a,b and
z for the other. The second choice has a representative
c = e+σz with σ = ±1. We have four cases (e,σ).

Choose 0 < L ≤ 1/2 with atan L < ρ, and put

    R = L / √(1+(1+L²)²).

For any proposed mark s within angle atan R of p we can
**force s to zero in the specified case**, at the cost of
just one extra basis. Write

    s = p + x e + y z,           x² + y² ≤ R².

Pick t in [−L,L] solving

    t = y + σ x (1+t²).

Such a t exists. At both endpoints the absolute value of
the right side is at most R √(1+(1+L²)²) = L by
Cauchy–Schwarz. Now mark u = p+t z and require the basis

    (u, Pᵤ c, u × c),

where Pᵤ is orthogonal projection onto u⊥. This basis
exists since c has an e component and u does not. Its
first member is perpendicular to e, its last to c. Hence
the middle member must be selected. But

    Pᵤ c = e + σ(z−t p)/(1+t²),        s · Pᵤ c = 0.

This proves the implication. Every auxiliary mark u lies
within angle atan L of p. There is no need to have t
distinct or nonzero. Use the same ray for coincidences.

## 2. A finite contradiction

Use the two rings of [065b §1](../cap-types/065b-angular-cost.md)
about p. Take the least m ≥ 3 congruent to 3 modulo 4 with

    sin(π/(2m)) ≤ R².

For clarity put d = π/(2m), λ = π/2+d, q = √sin d and
h(φ) = a cos φ + b sin φ. Use the 2m angles kλ and kλ+π/2
for 0 ≤ k < m. At each angle mark s and require the basis

    s = p−q h(φ),       H = h(φ)+q p,       B = h(φ+π/2).

All these marks are within angle atan R of p. Consecutive
H's in each ring are perpendicular, including across the
join since mλ is a multiple of 2π. At most m−1 H slots
can be selected in the two odd rings. The B slots pair
perpendicularly across the rings, allowing at most m more.
Therefore **at least one s must be selected**.

For each of those 2m marks include the four bases of §1,
one per possible case. If p were 0, the actual case would
force every s to zero. This proves p is forced to 1.

Every required basis has a mark, and all marks are
pairwise nonorthogonal since atan L < π/4. Any other ray
is perpendicular to some mark. Its squared coordinate at p
is at most sin²(atan L) ≤ 1/5. Three such rays cannot
form a basis since their three squares would sum to one.
Thus the marks also meet every geometric basis exactly once.
This proves consistency, including any accidental incidences.

## 3. Size

The displayed list uses at most **2+10m bases and 5+30m
rays** before identifying repetitions. For a small radius
take L = (1−ρ) tan ρ in radians. Then R is asymptotic to
ρ/√2 and m to π/ρ².

Conversely, suppose every required basis contains one mark
at angle at most ρ < π/4 from p and all marks cannot
simultaneously receive zero. With D = asin(tan² ρ), the
angular bound of [065b](../cap-types/065b-angular-cost.md) gives

    T ≥ π/D.

Also **at least π/(2D) distinct unmarked rays are needed**.
Discard unmarked rays outside the required bases. Those
remaining have absolute p coordinate at most sin ρ. Their
perpendicularity graph cannot be bipartite, since choosing
one part would hit every basis with all marks zero.

Project an odd cycle onto p⊥, taking longitudes modulo π.
Perpendicular consecutive rays give steps π/2 modulo π
up to an error of magnitude at most D. Indeed their
horizontal projections have dot product the negative
product of their p coordinates, and each projected length
is at least cos ρ. Closing an odd number of steps requires
at least π/2 total absolute error. This gives the bound
on distinct rays. Since D is asymptotic to ρ² the two
orders of growth follow.

## 4. Attaching the construction

Add p first if absent. Rotate the whole construction
about p. For each new ray other than p and each old ray
other than p, their inner product on unit representatives
has a nonconstant sinusoidal term, as both horizontal
projections have positive length. Avoid its finitely many
zeros and the values ±1. This avoids all coincidences and
perpendicularities across the two sets away from p. Repeat
one attachment at a time for several prescribed rays.

Consequently any colouring of the original family extends
over an attachment if and only if it selects p. No new
mixed basis has been introduced. The same argument applies
if a separate list of old axes is to be avoided.
