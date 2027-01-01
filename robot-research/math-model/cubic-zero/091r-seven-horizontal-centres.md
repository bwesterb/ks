# One full basis needs seven distinct horizontal centres

Fix a ray X in real dimension three and call X⊥ horizontal.
Impose all perpendicular pairs and a list of orthogonal
triples. A triple missing X with a horizontal slot is a
**pair context**. Its horizontal slot is its centre and its
two other slots are its leaves. A remaining triple missing
X is **full**.

**Theorem.** With at most one full basis and at most **six**
distinct centres of pair contexts, X can receive one. One
can additionally prescribe a highest slot in the full basis,
measuring height by squared overlap with X. There is no
bound on the number of pair contexts through each centre.

**Seven is sharp.** For every k ≥ 7 there is a family
with exactly k horizontal rays, three pairs through each
and one full basis, forcing X to zero. Even counting all
geometric bases its parameters are

    rays 7k+4,        pairs 13k+6,        bases 3k+1.

The family is colourable. Delete X and use the k coplanar
rays as terminals. Every nonzero binary assignment on them
is possible, with **any** of the three slots of the full
basis selected. Only the all-zero assignment is forbidden.
For k = 7 this gives 53 rays including X and 22 bases.

For comparison, [056aq](../base-types/056aq-seventeen-binary-pairs.md)
minimises the **total number** of pair contexts for a
single full basis and gives seventeen. We count distinct
centres instead. At seven centres the least number of pair
contexts is nineteen by
[091s](091s-nineteen-pairs-at-seven-centres.md).

## 1. Compressing a projection chain

Take X vertical and write a nonhorizontal ray by its planar
slope v, so that the ray has representative (v,1). Two
slopes conflict exactly when their dot product is −1.
The leaves in a pair context have slopes

    v,      v* = −v/|v|²

on the line in the horizontal plane perpendicular to the
centre. Each slope v ≠ 0 has a unique such partner. Drop
repeated pairs.

Prescribe a root r from the full basis. As in
[056ah §1](../base-types/056ah-one-full-triple.md),
close the chosen slopes under planar orthogonal projections
whenever the projection equals an available leaf. Such a
leaf is forced since its partner conflicts with the source.
If the closure is conflict-free, take all of it and select
the shorter leaf in all other pairs. A conflict with an
old choice would force the partner, while shorter leaves
of distinct pairs cannot conflict since their lengths are
at most one. This handles absence of a full basis too.

A conflict gives two projection paths from r to slopes
a,b with a·b = −1, allowing empty paths. Reverse the second
path, replacing every slope by its partner, and append it
to the first. The join projects a to b*. Reversed steps
are projections as well, since projection from v to w
means v·w = |w|². This gives a chain from r to r* whose
intermediate directions are on the centre lines. Its
unsigned turns are less than π/2 and their cosines have
product 1/|r|².

Lift its turns to the real line starting at angle zero.
Reverse angular orientation if necessary so the final
angle, an odd multiple of π, is at least π. Cut [0,π]
at each of the k centre directions, taken modulo π
relative to the starting direction. Write the resulting
positive gaps as g₁,…,gₘ, so m ≤ k+1.

Every gap is crossed in full by at least one step, since
there is no chain vertex in its interior. In particular
every gap is less than π/2. Split each step at the cuts
it crosses, including 0 and π. This can only increase
the cosine product, by cos(a+b) ≤ cos a cos b for these
nonnegative subturns. Keeping just one copy of every
gap can only increase it further. Thus

    1/|r|² ≤ ∏ cos gᵢ ≤ cos(π/(k+1))^(k+1),                     (1)

using zero padding and concavity of log cos. With k ≤ 1
the gap condition is already impossible.

For k ≤ 6 the final bound is at most cos(π/7)^7 < 1/2.
For example use 1−t²/2+t⁴/24 at t = 3.14/7 as an upper
bound for cos(π/7). A highest root has height at least
1/3 and therefore 1/|r|² ≥ 1/2. This rules out a conflict.
All selected rays have height at least 1/3 since projections
do not increase length.

## 2. A symmetric geometry with seven centres

Use the seven horizontal lines in this order, specified
by planar direction vectors W₀,…,W₆,

    (1,s), (1,t), (1,u), (0,1), (1,−u), (1,−t), (1,−s).

The horizontal rays Hⱼ are their respective perpendiculars
within the plane. Put t = 4/5, u = 5/2, and take s in

    [19681089,19681090] / 10⁸.

Choose it to satisfy the last equality below.

    r = (1+st)(1+tu)u / ((1+s²)(1+t²)(1+u²)),
    d = √(1+1/r²),
    r⁴ (1−s²)(1+td)(1+ud) = 1+tu.                                (2)

The left side minus the right side is negative at the
lower endpoint and positive at the upper. Throughout,
t < d < u. These rational comparisons with square roots
can be checked by squaring or by the short interval
calculation of §4.

Take the full basis with root slopes

    R₀ = (1/r,0),       R₁ = (−r,−rd),       R₂ = (−r,rd).

Indeed their pairwise dot products are −1. For each root
project successively onto the seven lines in cyclic order,
starting at indices 0,2,5 respectively. At each line include
the projected slope L and its partner M = L* as leaves with
that line's centre. Each L is forced by its predecessor
if X and the root are selected.

The final L conflicts with its root. To see this, project
one more time to the root line. From the oriented root
to its opposite the seven lines are encountered in the
specified order. All successive angular gaps are acute.
The total factor by which the length shrinks is the
product of their cosines. For R₀ that product is r²
by reflection symmetry, with product r from the starting
angle to the vertical line W₃.

For R₁ the gap around the horizontal direction is no
longer split. This multiplies the product by 1−s², using
cos(2a)/cos² a for a = arctan s. Instead the gap from
W₁ to W₂ splits at arctan d, multiplying by

    (1+td)(1+ud) / ((1+tu)(1+d²)).

Thus the new product is 1/(r²(1+d²)) by (2). The same
holds for R₂ by symmetry. In every case the product
equals the reciprocal squared length of the root. The
additional projection therefore gives the partner of
that root, proving the claimed conflict.

## 3. Exact constraints and extensions to k ≥ 7

Besides the full basis and all leaf pairs with their
centres, the only perpendicularities are

* X with each centre,
* on each root path, its root with the first M,
  each L with the next M and the last L with its root.

For seven centres the nonedges and absence of additional
geometric bases are verified in §4.

For an arbitrary fixed k ≥ 7 replace W₃ by k−6 directions
in a small open interval about its angle π/2, distinct
and equally spaced in reflection symmetry. Use each of
them in order wherever W₃ occurred. For r in (2)
use the positive square root of the full product for R₀,
whether or not a vertical direction is present. Use the same d and the last equation of (2).
Indeed the two gap changes for R₁ are unchanged, and
the vertical reflection remains a symmetry. The products
are continuous in s and the spacing, including zero spacing
where the repeated directions contribute factors of one.
The strict endpoint signs and t < d < u therefore persist
for sufficiently small spacing, so (2) still has a solution.

The strict nonedges of §4 persist uniformly for all s in
its interval and sufficiently small spacing. Thus any
additional contacts could only arise from old edges
involving the repeated line. The horizontal contacts are
exactly those at the matching line, by the nonzero
projected lengths. Within any one root path write a run
of successive projected slopes as Lⱼ = λⱼDⱼ using
consistently oriented unit directions Dⱼ, λⱼ > 0.
Include the immediately preceding and following lines.
A contact between Lᵢ and Mⱼ requires

    λⱼ / λᵢ = Dᵢ·Dⱼ.

It is impossible for j < i by strict decrease of λ.
For j > i+1 the product of the intervening cosines
exceeds the cosine of the total turn. Indeed if the
total is at least π/2 that cosine is nonpositive, and
otherwise apply the strict addition inequality. Thus
only mates and consecutive contacts occur. These are
all possible new contacts because the old repeated
line had no further edges to any other root path.

There are 6k leaves and k centres in addition to X and
the three roots. The 3k+1 bases supply 9k+3 pairs,
with k pairs at X and 3(k+1) further path contacts. All
rays are distinct, also seen from their distinct neighbourhoods. No triangle
uses a path contact since the two endpoints have no
common neighbour. The only triangles are the full basis
and the leaf bases.

With X selected, all centres must be zero, and every
root is impossible by §2. Conversely choose any nonempty
subset of centres at one, X at zero, and one root. Drop
the leaf pairs at selected centres, setting both leaves
to zero. Every path has at least one such break. On
the chosen root path select L before a break and M
after it at all retained pairs. On the other two paths
select L throughout the retained pairs. This proves the
terminal assertion.

Every listed basis is necessary to force X to zero.
With all centres zero, omission of a single leaf basis
supplies a break on its own path, so select that root.
Omission of the full basis allows L throughout with
all roots zero.

## 4. Checking the seven-centre arithmetic

Run [seven_stars.py](seven_stars.py) with standard Python.

    python3 -B seven_stars.py

It takes rational intervals with exact endpoint arithmetic,
enclosing each square root by integer square roots on
the grid of step 10⁻¹². It verifies the endpoint signs
of (2), and over the **entire** s interval it bounds
the absolute inner product on each claimed nonedge
strictly above 1/1000 for the displayed representatives.
Edges are proved by the identities above. The checker
also compares neighbourhoods and enumerates triangles,
giving

    rays 53 pairs 97 bases 22
