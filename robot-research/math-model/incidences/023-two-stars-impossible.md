# Two disjoint threefold stars cannot occur on 29 rays with 11 bases

**Theorem.** Suppose eleven distinct required orthogonal triples cover
29 distinct real lines in dimension three. Two rays v,w each lie in
three of those triples, with no required triple containing both. Then
the family is colourable, even with all other orthogonal pairs forbidden
to receive two 1s.

This closes all three profiles left by [020](../threefold/020-two-stars.md).
No assumption on smaller orders is needed. The two stars have six leaves
each and the remaining five bases are loose. If the required list includes
every triple, the short proof below suffices. For arbitrary required
triples one more estimate does the work.

## A rigid orbit around a centre

Say a loose base saturates a star if it sends three edges to its leaves.
At most one of the three goes to each star base, since disjoint orthogonal
bases share at most one orthogonal pair between them. Also each loose ray
can be perpendicular to at most one leaf, since two leaves span the
plane perpendicular to the centre. Thus the loose base has one ray
matched to each star base and is untouched by the centre.

**Orbit lemma.** All bases saturating a fixed threefold star are among
the four quarter-turn images of any one such base about the centre.

Take a saturating base A with unit rays eᵢ signed so aᵢ = v·eᵢ > 0,
where v is the unit centre. Put pᵢ = eᵢ − aᵢv in the horizontal plane
and let R be the quarter-turn about v. We have

    Σ aᵢpᵢ = 0,       pᵢ·pⱼ = −aᵢaⱼ   for i ≠ j.

The horizontal pairs are the lines of pᵢ and Rpᵢ. The three pᵢ
are pairwise nonparallel since A is a base and each aᵢ is nonzero.
Any other saturating base projects to one line from each pair.
If just one choice, say i, is changed, the signs of the other two
vectors must stay the same up to common reversal, to keep their
dot product negative. But Rpᵢ has opposite nonzero dot-product signs
with the other two by the sum above. This is impossible. Changing
two choices also fails by applying R to all three.

For a fixed choice, the lengths |pᵢ|/aᵢ are unique. Their pairwise
products are fixed by the requirement that the rescaled projections
have dot products −1, and all lengths are positive. So only simultaneous
reversal of the projections is free, a half-turn. Changing all three
choices gives the other two quarter-turns.

In particular, at most four outside bases can saturate a threefold star.
Among any three, one pair is opposite in the orbit, meaning related by
a half-turn, and the other two pairs are adjacent.

## A missing loose edge

Suppose there is no colouring. By 020 exactly one centre, say v,
meets a leaf of the other star at a right angle. In particular
the common normal L of v,w is a leaf of w. The rows of 020 are

| loose bases touched by v,w | edges between leaf sets | missing edges from the row maximum |
|---|---:|---:|
| 1,2 | 4 | 0 |
| 2,2 | 3 | 0 |
| 2,2 | 4 | at most 1 |

A missing edge in this count is either a missing join between two loose
bases, or a shortfall from three leaf edges between an untouched loose
base and a star. Thus for at least one of the stars exactly three loose
bases are untouched and all three saturate it. If two loose bases
lack a join, the last row applies and **both** stars have this property.

For a saturated triple of loose bases, the two adjacent pairs either
both have a join or neither does, by rotation. Thus if its opposite
pair is joined, all three pairs are joined, since only one join can be
missing. We first rule out an absent opposite join for both stars.

If both opposite pairs are unjoined, they are the very same pair A,B.
Then the product of the half-turns about v,w preserves A. It rotates
about L through twice the acute angle between the centres. This is
strictly between 0 and π by 020. It acts as a signed permutation on A.
A diagonal signed permutation with determinant one would have angle
0 or π. A transposition with angle different from π would fix a line of
A pointwise, impossible since L is a star leaf. Thus the permutation
is a three-cycle. Its angle is 120°, so the angle of v,w is 60°, and
L has all three absolute coordinates 1/√3 in A.

The third saturating base at v is C = R or R⁻¹ applied to A.
It is untouched by w, since rotating w back gives, with suitable signs,

    v/2 ± (√3/2)L.

No coordinate of this vector in A vanishes, since no |aᵢ| is one.
Thus C is also the third saturating base at w. The product of suitably
signed quarter-turns about v and w must preserve A. Its trace is

    (v·w)² ± 2(v·w) = 1/4 ± 1,

by the quarter-turn matrix vvᵀ ± [v]×, where [v]× acts by cross product.
This trace is not integral, impossible for a signed permutation.

## If one saturated triple of loose bases is fully joined

Now there is a centre with exactly three untouched loose bases, all
saturating it and pairwise joined. Use v for that centre in this section.
Put cᵢ = aᵢ² in one of these bases A, using the notation of the orbit
lemma. A join to the opposite base requires cᵢ = 1/2 for some i, since
the half-turn matrix in A is 2vvᵀ − I. The two joined rays are eᵢ
and its opposite image. Both are perpendicular to the same star leaf,
giving an additional triple. **This already proves the theorem for a
full list of bases.**

For arbitrary required triples use the adjacent join as well. The
quarter-turn matrix has nonzero diagonal entries cᵢ, and an off-diagonal
zero requires cᵢ cⱼ = cₖ with distinct indices. Together with Σ cᵢ=1
and a value 1/2, this forces the multiset {1/2,1/3,1/6}.

Consider the horizontal leaf pair associated with the index of height
cᵢ = 1/6. Of these leaves one is met by two loose rays from the opposite
bases and the other by one from the third base. Neither leaf has any
other loose neighbour, since the two other loose bases touch the
centre. Each has at most one additional neighbour from the other star.
Indeed any ray not at its centre meets at most one leaf there, and an
edge to its centre precludes leaf edges by the disjoint-base rule.

In each leaf's perpendicular plane the two mates form the quarter
boundaries. Each of the above loose blockers makes angle
α = asin(1/√6) with the horizontal mate. The two blockers from the
opposite bases lie in **different** quarters, since the half-turn
reverses the horizontal projection only. At the leaf with two such
blockers there is therefore a quarter containing a single such blocker,
even if the other star contributes one more. At the other leaf this
also holds unless both its blockers are in the same quarter.

Relative to the private allowance of [011](../twelve-bases/011-bowtie-bound.md),
a quarter with a single such blocker loses at least

    2f(π/4) − f(α) − f(π/2−α) > 0.0032,
    f(t) = (2/π) asin(sin(t/2)/√2).

This is the difference of the equally spaced and actual polygon
sums in that quarter. For the leaf with two blockers in one quarter
and none in the other the loss is at least

    4f(π/4) − f(π/2) − 3f(π/6) > 0.0129

by concavity. Thus the two leaves together save more than 0.0064.
These savings are against the individual private bounds. Summing
those bounds never exceeds the pooled private allowance used in 020.
The largest total there was 1.00583021. The new upper bound is
0.99943021, below the required one, a contradiction.

[check.py](check.py) uses directed arithmetic on these two constants
and runs the finite check of 020 to verify the three rows and their
scores. Run `python3 -B check.py` from this folder. The geometry and
the combinatorial interpretation are hand proofs.

## Limits

The proof requires the two stars to be disjoint. It does not cover a
required base containing both centres, or a single threefold star together
with smaller components. It eliminates one more incidence structure.
It does not raise the overall ray bound.
