# One full triple and eight binary pairs always extend

**Hand theorem.** Fix a real ray x in dimension three. Give a list
of at most nine orthogonal triples, imposing at most one selection
on every perpendicular pair and exactly one in each listed triple.
Suppose at most one listed triple consists entirely of rays distinct
from x and nonorthogonal to x. Then **x can be selected**.

Thus nine triples forbidding x at one need at least two full
triples, with no bound on the number of rays. In particular a
context proof of this kind with just one full triple needs at
least nine pairs of active choices. No computer-assisted result
is used.

The main estimate is more general. Given b binary pairs and
a prescribed active ray r, if these pairs prevent selecting r
together with x, its squared overlap with x satisfies

    c(r) ≤ c_b = p_b/(1+p_b),
    p_b = cos(π/(b+1))^(b+1)                for b ≥ 2.              (1)

No obstruction is possible for fewer pairs. The bound is sharp
for a single additional prescription. Two facts let us go
further when all **three** choices of one full triple must fail.
The obstruction must use at least three long pairs, and the long
choices in the first three pairs available by short chains of
implications have to separate the three starting choices.

## 1. Projection chains

Choose x as vertical. Ignore triples through x and discard
horizontal rays, meaning those perpendicular to x. What remain
apart from the possible full triple are disjoint **binary pairs**
of active choices. An active ray is nonorthogonal to x and
distinct from it. Its partner in such a pair is uniquely determined
by it and x, so repeated pairs may be dropped.

Represent an active ray by its planar slope a, the vector for
which (a,1) lies on the ray. Then

    c(a) = 1/(1+|a|²),          a* = −a/|a|².

Two rays conflict exactly when their slopes have dot product −1.
A binary pair is a,a*. Without a full triple, take the shorter
member of each pair, breaking ties arbitrarily. No two can
conflict, since two vectors of length at most one having dot
product −1 are opposite units and belong to the same pair.

Prescribe a slope r. Close it under orthogonal projection onto
the lines of the binary pairs **whenever** the result is one
of that pair's two options. Indeed a projected option a is
forced, since its opposite a* conflicts with the projecting
slope. If the reached slopes are conflict-free, take them all
and finish as before by taking the shorter option from each
remaining pair. A conflict with a reached slope would mean
the opposite option had already been reached. This is the
projection argument of
[024c](../single-centre/024c-conway-kochen-rigidity.md).

Suppose therefore that two reached slopes conflict. Among all
reached z, choose two projection paths from z to a conflict
with fewest total steps m, allowing an empty path. A projection
step fixing its input can be dropped, so lengths decrease
strictly along either path. The m steps use **different pairs**.

* On one path a repeated option is impossible by strict decrease.
  Reaching its opposite gives a conflict with the earlier option,
  and even the preceding slope already conflicts with that option.
* Across the paths a common option would let us start there and
  shorten. Opposite options give a conflict as soon as both have
  been reached. Even if both are the final options, a final
  projection can be dropped since the other option is on that line.

Write the paths as z = A₀,…,Aᵢ and z = B₀,…,Bⱼ. Form one chain

    z = A₀,…,Aᵢ, Bⱼ*, Bⱼ₋₁*,…,B₀* = z*.

Each vector is the orthogonal projection of its predecessor
onto its own line. At the join this follows from Aᵢ·Bⱼ = −1.
On the reverse part use Bₖ·Bₖ₋₁ = |Bₖ|², giving
Bₖ*·Bₖ₋₁ = −1. The m intermediate vectors are actual options
from distinct pairs. This also covers a path of length zero,
where the join itself touches an end of the chain.

Take the m+1 unsigned angles of the steps, all less than π/2.
Their sum is at least π, and their cosines have product
|z|⁻² by telescoping the ratios of lengths. Since m ≤ b there
must be at least two pairs. Padding by zero angles to b+1
terms, apply concavity of log cos to obtain

    1/|r|² ≤ 1/|z|² ≤ p_b.

This proves (1). For sharpness take |r|² = 1/p_b, rotate its
planar direction by π/(b+1) at each step and project onto
the new line. The final vector is r*. Use the b intermediate
vectors as binary options, each paired with its opposite under
the star operation. All are forced by r and the last conflicts
with r. Complete each pair by its horizontal normal.

For later use the following bounds suffice.

| b | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|
| Strict upper bound on c_b | .297 | .326 | .347 | .364 |

They follow by substituting the rational upper bound
1−t²/2+t⁴/24 for the cosine with t = 3.14/(b+1).

## 2. At least three pairs away from unit length

Suppose now that one full triple and at most eight binary pairs
give a contradiction. Call the three slopes in the triple roots.
Each root is impossible with the binary pairs alone, since choosing
it would also meet the triple. Their c values sum to one. In
particular each root has length greater than one by (1).

In pair i write Tᵢ for the longer option and Sᵢ for the shorter,
breaking ties arbitrarily. Order the pairs by nonincreasing
lengths |Tᵢ|. We claim

    |T₃|² > 1.01.                                                 (2)

Use a root of squared overlap at least 1/3, hence of length at
most √2. Its chain from §1 has at most nine turns. Write their
angles as θ. Since −2 log cos θ ≥ θ², and the product of the
cosines is at least 1/2,

    Σ θ² ≤ 2 log 2.

Suppose at most two pairs have |Tᵢ|² > 1.01. Then all but
at most two intermediate vectors have squared lengths in
[1/1.01, 1.01]. Those in this interval form a consecutive
block by nonincrease of lengths. At most four turns are
outside the block, counting both ends. Pad with zeros if
necessary and designate four exceptional turns. Each other
turn is below .15 radians since its cosine is at least
1/1.01 > cos(.15). The total angle is at most

    √(8 log 2) + 5·.15 < π

by Cauchy–Schwarz, using log 2 < .7. This contradiction proves (2).

## 3. Long choices forced by different roots

Say that an option is blocked by a slope if the two have dot
product −1. In particular Sᵢ blocked by a root makes Tᵢ its
orthogonal projection. Because |Sᵢ| ≤ 1 and all roots have
length greater than one, Sᵢ cannot equal a root. It can be
blocked by at most one root. Otherwise it would be the third
member of their orthogonal triple.

Besides its own partner and the roots, the only possible
blockers of Sᵢ are **earlier** Tⱼ. Indeed lengths must multiply
to at least one, and equality would give the very partner Tᵢ.

**Claim.** Among the first three pairs, if Sᵢ is blocked by
root a and Sⱼ by a different root b, then Sⱼ cannot also be
blocked by Tᵢ.

Otherwise the path of slopes a,Tᵢ,Tⱼ,b uses two projections
followed by a reversed one. Its three angles are less than π/2,
with sum at least the angle δ between a and b. Put R = |a| |b|.
Then cos δ = −1/R, and the product of the three turn cosines
is |Tⱼ|²/R. As in §1 this gives

    1.01 < |Tⱼ|² ≤ u = R cos³(δ/3).

If the third root has squared overlap d, then

    R² = 1 + d/(c(a)c(b)) < 4.68.

Indeed d < .364 and c(a)+c(b) > .636, with both below .364.
Their product thus exceeds .364 · .272. On the other hand
the triple angle identity gives

    (4u+1)³ = 27 R² u.

The left side divided by u increases for u ≥ 1.01 and already
(4·1.01+1)³ > 27 · 4.68 · 1.01. This proves the claim.

## 4. Omitting pairs before testing each root

For a fixed root we can remove an initial sequence of pairs
whose short options are compatible with that root. Any solution
for the root and the remaining pairs extends by those short
options, since their other blockers could only be earlier long
options. More generally we may skip over a retained pair in this
removal if its long option does not block the short option being
removed. There is no issue if a long option is itself the root,
since its short option would then be blocked.

Suppose the first two short options between them are blocked
by at most one root. For the other two roots omit both pairs.
For at least one of those two roots we can also omit the third
pair. Thus the sum of the three squared overlaps is at most

    c₈ + c₆ + c₅ < .364 + .326 + .297 < 1,

a contradiction.

Hence S₁ is blocked by one root a and S₂ by another b. By the
claim T₁ does not block S₂. Omit the second pair for a and the
first pair for b. If the third root does not block S₃, it can
omit all three pairs. This gives another contradiction,

    2c₇ + c₅ < 2·.347 + .297 < 1.

So the three short options have three different blocking roots.
The claim prevents any earlier long option from blocking a
later short option in these three pairs. Each root can therefore
omit **both** pairs other than its own. But 3c₆ < 1. This
completes the proof.
