# At least four trees for twelve bases on 29 or 30 rays

Use the frames and valuation of
[080](080-integral-turns-in-every-ring.md). A frame is a
geometric basis or a remaining perpendicular pair with a
dummy third slot. A turn is a comparison between two frames
at one of their common original rays. Two frames are in
**the same class** here if their transition matrix is
integral, whether or not they share a ray. This equivalence
relation restricts at each ray to the one in 080.

**Theorem.** Take a KS family of 29 or 30 distinct real rays
covered by exactly twelve geometric bases. Let E count the
remaining perpendicular pairs. For **every** valuation, the
forest in 080 has at least **four** trees. Thus there are
at least

    28 + E − n

integral turns, even choosing the comparisons acyclically
at each pivot. At a place above two they are all irrational
multiples of π. With the external theorem used in
[080b](080b-transcendental-turns.md) the same lower bounds
apply to turns transcendental over ℚ(π).

| Situation | Minimum E | Minimum comparisons |
|:---|---:|---:|
| 29 covered rays | 26 | 25 |
| 29 rays, eleven patterns in §4 | 27 | 26 |
| 29 rays, lines 33, 41, 44, 49, 51 | 28 | 27 |
| 29 rays, lines 45, 52, 53 | 29 | 28 |
| 30 covered rays | 27 | 25 |

The argument below is by hand from earlier computer-assisted
bounds. The key point is that if there were just three trees,
many groups of three frames would each have to be leaves in
**all three trees**.

## 1. Counting groups of integral turns

Put F = 12 + E. At each ray x let kₓ be its number of frames,
pₓ its number of classes and δₓ = kₓ − pₓ. Write D = Σ δₓ.
As in 080, keep one incidence per class per ray, obtaining
a forest with

    t = n − 24 − E + D,        1 + Σ_{x in B} δₓ ≤ t

for each frame B, counting original rays. In particular
t ≥ 3. Suppose t = 3. Since every ray is covered,

    24 ≥ Σₓ rₓ δₓ ≥ D = 27 + E − n ≥ 24,

where rₓ is basis multiplicity and we used
[066f](../flat-cycles/066f-three-interior-edges.md) at 29
and [056ay](../base-types/056ay-ten-bases-away-from-every-ray.md)
at 30. Thus E = n−3, each basis has total δ equal to two,
and each ray with δ positive is private.

Two frames in the same forest tree cannot be in the same
class. The product along their path is nonintegral by 080
§1. Consequently a class has at most three frames, regardless
of which incidences were kept.

Within each class group the frames into connected components
by sharing original rays. In the corresponding incidence
graph include only original rays used in the class. It is
a forest, since a ring needs at least five frames. A connected
group of g frames therefore contributes g−1 to D, counting
each used ray once less than its number of uses there.
In particular there are F−D groups. Write a,b,s for the
numbers of groups of sizes 3,2,1. Then

    3a + 2b + s = F,     2a + b = 24,     a = 48 − F + s.

Hence a is 10+s or 9+s respectively, and b ≥ 0 gives
s ≤ 2 or 3. Call the groups of size three full. Each full
group supplies exactly one frame in every tree.

## 2. Trimming to the full groups

In each tree take the minimal subtree joining its full-group
frames. Call it the trimmed tree. Each ray in a trimmed tree
has δ zero. Here is why.

If x has δ positive, some class has at least two incidences
there. Write xB for its kept edge and xC for another. B and
C are in different trees. Switch the kept edge to xC. The
piece detached from B on the x side can contain **no**
full-group frame. Otherwise its full group would now occur
twice in the tree of C, an impossibility for the new forest.
In particular x cannot occur on a path joining two full-group
frames.

We next show that **every full-group frame is a leaf** of
its trimmed tree. First take a full group A having a pair
frame P. This P uses at least one ray of positive δ by
connectedness of A. Hence P is a leaf. In each other tree
the corresponding frame P′ of A is a leaf as well, by
the following matrix argument.

For each other full group H, write Q,Q′ for its frames in
the trees of P,P′. Along the path P to Q, scale the transition
matrix by a scalar making the minimum entry valuation zero
and reduce. The result has rank one, with column space
supported on exactly the two slots **other than the starting
pivot**. This follows by the noncancelling product in 080 §1.
Thus the column line detects the first edge of the path.

Passing from P,Q to P′,Q′ multiplies the matrix on both sides
by integral orthogonal matrices, invertible after reduction.
We may use the same scaling. The left multiplier is fixed
independently of H, and the right multiplier does not change
the column space. Since all the paths from P start the same
way, the same is true from P′. This makes P′ a leaf. Finally
every full group has a pair frame. Otherwise all three would
be bases sharing only private rays, which is impossible.

## 3. There is too little room for branching

A frame internal to a trimmed tree must have two slots of
δ zero. A pair frame of this kind forms a singleton group.
For a basis the remaining slot x has δ two. If the basis
belongs to a group of size two, the incidence at x must be
the repeated one in that group. The second unit of δₓ then
requires a further repeated class at x.

In fact **no ray can have two repeated classes** when there
is a full group. Apply the switching argument of §2 to both
kept edges at x. Every path from x to a full-group frame in
its tree would have to start along both edges. Thus every
internal frame in the trimmed trees belongs to a singleton
group. Internal frames have degree exactly two there.

Let h be the total number of internal frames over the trimmed
trees. Then h ≤ s. Contract each such frame to an edge
between ray vertices and remove the leaves. There are exactly
3+h ray vertices left, since each tree remains a nonempty
tree, possibly a point. Each ray has kₓ ≤ 6 by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
Indeed each basis through it and each extra neighbour cost
a different basis touching its perpendicular plane, since
two extra neighbours in one basis would complete each other
at x, and every neighbour is covered.

There are exactly 3a leaves. Counting the excess of degrees
over two in the three trees gives

    3a ≤ 6 + 4(3+h) ≤ 18 + 4s.

But a ≥ 9+s and s ≤ 3. This contradiction proves the theorem.

## 4. The rows with higher E

This updates [note 12 §A](../../for-math-model/012-sixteen-of-the-forty.md).
Use [line_bounds.py](line_bounds.py) with the incidence patterns
of [flat12](../flat-data/flat12.txt), discarding the 22 patterns
of 066f. For each of the others take the maximum of 26 and
the bound of [056r](../base-types/056r-blocked-candidates.md).
Also use [066g](../flat-cycles/066g-high-ordinary-pair.md),
[066e](../flat-cycles/066e-ordinary-comparison.md) and
[066h](../flat-cycles/066h-seven-patterns.md).
Grouping by the strongest applicable bound gives

* E ≥ 26 on lines 5, 6, 8, 16, 17, 23, 24, 25, 35, 36, 37, 38.
* E ≥ 27 on lines 26, 30, 31, 32, 39, 40, 43, 46, 47, 48, 50.
* E ≥ 28 on lines 33, 41, 44, 49, 51.
* E ≥ 29 on lines 45, 52, 53.

The turn counts concern **different frame comparisons**, which
can give repeated numerical angles. Neither a real placement
nor equality in the bounds is asserted on any of these rows.
