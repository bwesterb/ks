# Wide turns keep islands apart

Keep the real uncolourable family and specified bases of
[038b](038b-touching-islands.md). Set c = 1/√2. Consider
two islands with selections S and T. A point p in the first
and q in the second have projective angular separation δ. All
inequalities below hold also on the closures unless stated
strictly. For a ray y in T∖S, its blockers in S are precisely
its neighbours in the graph on the changed rays S △ T.

**Theorem.** If y has two blockers x,z in S at angle θ, then

    δ ≥ d(θ) = (1/2) asin(tan²(θ/2)).                          (1)

The same applies in reverse. For example, two blockers at 60°
force at least 9.7356…° of separation. A pair of islands at
distance less than 15° requires the absolute dot product of
any two blockers of a changed ray to exceed 1/3.

## 1. One turn and two

Choose unit representatives of x,z towards p. They have
nonnegative mutual product, so their ordinary angle is θ.
The projection of p along the unit bisector of x,z is at
least c/cos(θ/2). Since y is perpendicular to both,

    |p·y| ≤ √(1 − c²/cos²(θ/2)) = c √(1−tan²(θ/2)).

By contrast |q·y| ≥ c. Subtract the corresponding angles
to y to obtain (1), using

    cos²(π/4+d) = (1−sin(2d))/2.

The bound is sharp for these three local constraints. Take
p in the plane of the bisector and y at equality, then move
towards y by d(θ).

If the changed graph has an edge x ⟂ y with x in S and y in T,
let θ be the largest angle between blockers of y in S. Let φ
be the corresponding quantity for x in T. Use zero for a
singleton. Set

    b(θ) = 1 − √(1−tan²(θ/2)).

The two estimates on the orthogonal components of p−q give

    2 sin(δ/2) ≥ c √(b(θ)² + b(φ)²).                           (2)

Use the signs of p,q making their angle acute or right.
One may keep the maximum of (1) at both ends and (2).
For each y all its blockers lie on one arc in the circle y⊥.
Indeed orient them towards p. Their angles from the projected
p are bounded in absolute value by acos(c/‖proj p‖) ≤ 45°.
Thus the same calculation with the two extreme blockers
also controls the whole span of the chosen marks there.

## 2. A path between the failed bases

Suppose now that S fails only on G, T only on F, with F ≠ G.
The following applies even to independent one-failure choices
unrelated to caps. Use the bipartite graph on S △ T. There
is a directed path

    a₀ → b₁ → a₁ → ⋯ → aₖ₋₁ → bₖ,

from a₀ in S ∩ F to bₖ in T ∩ G, where

* aᵢ ∈ S∖T, bᵢ ∈ T∖S,
* forward steps aᵢ → bᵢ₊₁ are perpendicularities,
* backward steps bᵢ → aᵢ belong to specified bases Fᵢ.

This is [060h §1](../holonomy/060h-six-alternating-paths.md).
Take A = S and B = T∖S. Their union meets every basis. The
common selected rays are isolated, so paths from any other
A singleton, whose ray must be common, cannot reach the target.
The only B singleton comes from G. Equivalently, if bₖ were
unreachable, switching to S on just the reachable part would
repair T. This refines the undirected chain of
[round 33](../../notebook/33-the-pattern-rule.md#3-one-mistake).

Take a simple path. Write F₀ = F, Fₖ = G. Then the k+1 bases
are distinct and successive ones are disjoint, with the
forward step giving their unique contact. Complete each such
contact to a frame Cᵢ = {aᵢ₋₁,bᵢ,nᵢ} by its unit normal.
These normals need not be rays of the system.

Back on islands, put

    α(δ) = 2 atan √(sin(2δ))        for δ ≤ π/4.

Every internal turn Cᵢ → Fᵢ about bᵢ, taking aᵢ₋₁ to aᵢ,
costs at most α(δ) by (1). Likewise every internal turn
Fᵢ → Cᵢ₊₁ taking bᵢ to bᵢ₊₁ has that bound. The two
end turns at F and G are not controlled. In particular

* if δ < d(45°), **all 2k−2 internal turns are the unique
  shortest choices** in frame space,
* if the angle of the two endpoint rays is γ, then
  π/2−γ ≤ (k−1) α(δ), by following the a rays to aₖ₋₁,
* at δ = 0 the path must be direct, as also follows from
  [038b §2](038b-touching-islands.md).

## 3. A graph test from (1)

For each independent one-failure selection make one vertex.
Only selections passing the triple test of 038b §4 are
needed when coordinates are available. For 0 < d ≤ 45° join
two vertices provisionally if every changed ray has all pairs
of its opposite blockers at absolute product

    |x·z| > (1−sin(2d))/(1+sin(2d)).

Every pair of islands at distance **strictly below** d survives.
One can additionally use (2), or just the existence of the short
alternating path if the two choices miss different bases. In
particular any lower bounds on the number of close pairs, the
size of a largest component or clique, or the minimum vertex
cover transfer to this graph. The bounds in
[039c](039c-expanding-islands.md) use this implication.
