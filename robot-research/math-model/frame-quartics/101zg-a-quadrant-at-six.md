# A common open quadrant at the six-base threshold

**Theorem, computer-assisted.** In any finite uncolourable family
of real rays in dimension three, every closed projective arc of width

    w ≤ arccos(369/500) = 42.4386762066…°

misses at least **seven** required bases. Equivalently, if T counts
the listed bases and r(v) counts those through v, every such arc
in every plane satisfies

    Σ r(v) ≤ T−7

over the rays v on the arc. We may impose every perpendicularity.
No order or criticality bound is needed. The numerical angle is
slightly larger than the sharp prescription angle 42.4351708323…°
of [101zf](101zf-the-six-base-arc-bound.md).

In particular for any pole h, let M(h) count the listed bases
meeting h⊥ and let r(h) be zero when h is external. Integrating
the arc inequality around that projective line yields

    M(h)+r(h) ≤ π(T−7)/arccos(369/500).

Each basis through h contributes two rays there, every other
touched basis one. In particular if exactly six
bases avoid h⊥, **every arc of this width in h⊥ misses at least
one of the other bases**, even allowing either horizontal ray
to hit a basis through h.

## 1. Signs above the plane of the arc

Suppose at most six listed bases miss the arc. Select all system
rays on the arc. These are independent. If the selection could
be extended through the missed bases the whole family would be
colourable. Thus [101zf](101zf-the-six-base-arc-bound.md) gives
exactly six missed bases and its pattern (1), with unit endpoints
A,B satisfying

    0.738 ≤ p = A·B ≤ p₆ < 0.739.

Write a = 10, b = 11 as vertex names. Orient the twelve available
slots zⱼ to have positive products with both endpoints. Put

    rⱼ = (B·zⱼ)/(A·zⱼ).

The following are strict bounds.

| j | 0 | 1 | 2 | 5 | 6 | 7 | 8 | a |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower | .55 | .90 | 2.20 | 0 | 1.36 | 1.20 | .70 | 2.50 |
| Upper | .70 | 1.20 | 2.80 | .47 | 1.50 | 1.35 | 1 | 10 |

For a row l < rⱼ < u, its failure implies

    (Y₁ⱼ−lY₀ⱼ)·(Y₁ⱼ−uY₀ⱼ) ≥ 0,

where Yᵢⱼ are the two pole projections of 101zf. This is simply
(rⱼ−l)(rⱼ−u)(A·zⱼ)² ≥ 0. Use the original six pairs with the
six intervals of 101zf (2). The last eight rows of
[six_near.txt](six_near.txt) rule out these additional inequalities
one at a time by the integer matrix test of
[101zf §5](101zf-the-six-base-arc-bound.md#5-certificates-and-replay).
The final weight is for the displayed nonnegative form.
Run `python3 -B check_six_near.py` from this directory.

Call the plane of A,B horizontal. The projections of zᵢ,zⱼ into
this plane have scalar product of sign

    sign(1 + rᵢrⱼ − p(rᵢ+rⱼ)),

by the inverse Gram matrix of A,B. This is positive on the edges

    02, 06, 14, 18, 7b.

For the first two use the eight corners of the intervals for
p,rᵢ,rⱼ, since the expression is affine separately. For the other
three use p < r₁,r₇ < 1/p, each giving positivity against any
positive ratio. The [checker](check_six_near.py) repeats these
comparisons.

Thus on each displayed edge the two slots have nonzero, opposite
vertical signs. The same holds within each pair containing such
a slot, since its source on the arc is horizontal and is a strictly
positive combination of the pair. Take the unit vertical h making
h·z₀ negative. The resulting signs are

    slot   0 1   2 3   4 5   6 7   8 9   a b
    sign   − +   + −   − +   + −   − +   − + .

## 2. A quadrant meeting all six bases

Take λ = 19/40 and two horizontal directions

    U = λA−B,       V = (1−pλ)A + (λ−p)B.

These are nonzero and perpendicular. Consider rays with all three
products against h,U,V strictly positive after choice of sign.

The ray z₅ qualifies since r₅ < λ and its vertical sign is
positive. The ray −zₐ qualifies since its vertical sign is
positive and

    rₐ > 5/2 > (1−pλ)/(p−λ) > λ.

These give one ray in each of 45 and ab. For each of the four
remaining pairs we will use its omitted normal.

Write E = xA+yB for a source, x,y ≥ 0. Its ratio (B·E)/(A·E)
lies between p and 1/p. For 89 it is at least one since that
source is in the last sixth. The pair ratios straddle this number,
since E is a positive combination and one ratio is strictly to
one side by the table. The smaller ratios are attained at

    0 in 01,       3 in 23,       7 in 67,       8 in 89.

Each has negative vertical sign.

In horizontal coordinates A = (1,0), B = (p,s) with s > 0,
put D = (ys,−x−yp). It is perpendicular to E and satisfies

    D·U = s(x+λy) > 0,
    D·V = s((p−λ)x+(1−λp)y) > 0.

Its product with the lower-ratio slot is positive, as seen by
the same coordinates or by rotating E clockwise by a right
angle. The omitted normal can be scaled to D+c h since its
horizontal part is perpendicular to E and is nonzero. A purely
vertical normal would make both pair slots horizontal.
Orthogonality to the lower-ratio slot now gives c > 0. Thus
these four normals all qualify as claimed.

## 3. Extending through every touched basis

Rotate the two perpendicular horizontal directions together
by an arbitrarily small amount so every system ray outside
the horizontal plane except h avoids both quadrant boundaries.
Keep all six strict choices in §2.

Use the quadrant selection of
[051l §1](../connectivity/051l-quadrant-switches.md#1-four-choices-giving-v-zero).
Give h zero if present. For every other nonhorizontal ray orient
it positively against h and select it precisely when both
horizontal products are positive. This set is independent,
since any two representatives have strictly positive product.

For each horizontal ray d give it one if the unoriented line
perpendicular to d in the horizontal plane misses the selected
open quadrant, zero otherwise. Choose the rotation to avoid
these lines as boundaries too. Perpendicular horizontals have
opposite values and no selected nonhorizontal ray conflicts
with a selected horizontal. In a basis with d and two
nonhorizontal mates, the mates have opposite projected
directions on that line. Exactly one is selected when d has
zero. A basis through h uses two perpendicular horizontals
and is met as well.

This meets every basis touching the horizontal plane. Only
the six missed bases could be left, and §2 already meets them.
That contradiction proves the theorem.
