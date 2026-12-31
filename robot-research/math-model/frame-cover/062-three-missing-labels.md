# Three missing labels in the space of frames

Fix any finite set X of real rays in dimension three. Require one
selection per listed base and at most one per perpendicular pair.
We can discard rays in no listed base. Let r(x) count listed bases
through x. We study which **rays** cause failures as we vary a whole
orthonormal frame. This reverses the covering by **bases** as we
vary a single pole in [038](../islands/038-sharp-island-area.md).

For a generic reference frame, label a unit ray x by i if its
squared coordinate pᵢ = xᵢ² exceeds 1/2. Call an unlabelled ray a
gap. Almost every frame is generic, meaning no square equals 1/2.

**Theorem.** In an uncolourable system the following hold.

1. In every generic frame each label i needs a gap x with

       2|xᵢ| + √((1−2pⱼ)(1−2pₖ)) > 1,      {i,j,k} = {1,2,3}.     (1)

   We can choose all three witnesses with distinct incidences (x,B)
   in listed bases B. In particular |xᵢ| > √2−1.
2. If there is a single gap, then r(x) ≥ 3 and **all three**
   inequalities (1) hold at x. The bases through it span more than
   **11.95°** on its circle of length 90°. Also some base through
   x lies entirely off the three coordinate planes.
3. For a fixed ray, the fraction of frame space where it is a gap
   satisfying all three inequalities is exactly

       b = 1 − 3√2 log(2)/π = 0.06392242576…

   The total gap probability without imposing (1) is
   g = 3/√2−2 = 0.12132034355…, including this fraction b.

Here the span is the length of the shortest arc containing all
incident bases, regarded as points on the ray's
[frame circle](../holonomy/060-frame-rings.md). The single gap
case actually occurs, even with r(x) = 3. See §5. We give
pointwise tests for every pole in [062b](062b-spinning-a-frame.md).

## 1. Matching the missing labels

At a given label the labelled rays are independent by the projection
inequality for a perpendicular pair. Thus in a KS system every
label is absent from some base. In each base we **match the missing
labels to its gaps**, one to one, subject to (1).

Suppose x is the only gap in the base and the other rays y,z have
labels j,k. Expand the cofactor of xᵢ in the orthogonal matrix of
the base. Since yⱼ² and zₖ² exceed 1/2,

    |xᵢ| = |yⱼ zₖ − zⱼ yₖ|
         > 1/2 − √((1/2−pⱼ)(1/2−pₖ)).

For two gaps the two missing columns on these rows have an entry
of absolute value above 1/2 in each row and column. Indeed each
of their two-entry sums of squares exceeds 1/2. Match on those
entries. With three gaps each row and column has at least two such
entries, so again there is a perfect matching. An entry above 1/2
implies (1) directly. These arguments use 1/2 for the **absolute
entry** in the matching, and 1/2 for its **square** in the labelling.

Take one matched incidence for each label. The square root in (1)
is at most the arithmetic mean pᵢ. Thus 2|xᵢ| + pᵢ > 1, giving
the asserted bound. Its local constant is sharp. For the limiting
matrix let a = √2−1, d = 1/√2, take x = (a,√a,√a), and use

    y = (√a,−d,1−d),     z = (√a,1−d,−d).

These rows are orthonormal. Increasing the first entry of x
slightly and keeping the last two equal to u = √((1−x₁²)/2),
replace √a by u in y,z and d by (1+x₁)/2. This gives strict labels
2 and 3 while x is a gap.

## 2. A single gap requires a spread of bases

With a sole gap x, pick one base Bᵢ missing i for each i. All three
contain x and they are distinct. If k minimises |xₖ|, the base Bₖ
cannot contain any plane ray. Indeed its two other rays would have
to be the side partner and normal in some plane Hᵢ as in
[033](../frame-skeleton/033-frame-forest.md). For i = k the partner
is k-dominant since its k-square is 1−pₖ. For i ≠ k the normal has
k-square pⱼ/(pⱼ+pₖ) ≥ 1/2, strictly by genericity. Both cases would
supply the missing label. In particular the reference frame cannot
itself be a listed base if there are no interior triples.

On the projective circle in x⊥ the six other rays in the chosen
three bases are all different. Each label occurs twice. The rays
with label i lie in an open interval of length

    ℓᵢ = 2 acos(1/√(2(1−pᵢ))) = acos(pᵢ/(1−pᵢ)).

This interval is centred at the projection of axis i. These three
intervals are disjoint, so equal labels are consecutive in cyclic
order. Passing from the 180° projective circle of the six rays to
the 90° frame circle identifies opposite positions three apart.
The intervals between the two occurrences of each equal label
thus project to the three different successive gaps sᵢ between
the base points on the frame circle. Indeed the endpoints in
cyclic order have labels A,A,B,B,C,C up to permutation, so the
three steps start at positions 0,2,4, distinct modulo three.

Each sᵢ < ℓᵢ. By (1), pᵢ > (√2−1)², whence

    sᵢ < acos((√2−1)/2).

Consequently even the three chosen bases alone span more than
asin((√2−1)/2) = 11.95… degrees. This is a geometric addition to
the three edge-disjoint odd cycles through such an x from
[060e §4](../holonomy/060e-deleting-the-pivot.md).

## 3. Exact volume

Rotate the reference frame uniformly. Each absolute coordinate
t = |xᵢ| is uniform in [0,1]. For 0 < t < 1/√2, write the other
two squares as

    (1−t²)(1 ± sin 2θ)/2,

where θ is uniform modulo π/2 for purposes of the two symmetric
tests below. The gap condition is |sin 2θ| < t²/(1−t²). Hence its
conditional probability is

    A(t) = (2/π) asin(t²/(1−t²)).

For t ≥ 1/2 a gap satisfies (1) at i. For t < 1/2 square the
inequality after moving 2t to the right. The condition becomes

    (1−t²)² sin² 2θ < t⁴ − (1−2t)²
                    = (1−t)² ((1+t)²−2).

It implies the gap condition, with probability zero up to t = √2−1
and conditional probability

    D(t) = (2/π) acos(√2/(1+t))

between √2−1 and 1/2. At most one coordinate of a gap has
absolute value below 1/2 since two such coordinates leave a
dominant third. Failures of (1) at different indices therefore
have disjoint interiors.

The three possible labels each have probability 1−1/√2, giving
g. Subtract the three failure volumes to get

    b = g − 3 ( ∫₀^{1/2} A(t) dt − ∫_{√2−1}^{1/2} D(t) dt )
      = 1 − 3√2 log(2)/π.

For clarity, antiderivatives after omitting the common factor 2/π are

    t asin(t²/(1−t²)) + √2 asin(√2 t) − 2 atan(t/√(1−2t²)),
    (1+t) acos(√2/(1+t)) − √2 acosh((1+t)/√2).

Use 2 atan(1/√2) = π/2 − asin(1/3) and
acosh(3/(2√2)) = log(√2).

## 4. Two covering inequalities

Let n count all rays covered by the listed bases, m those with
r ≥ 2, and h those with r ≥ 3 and span above the bound in §2.
For an uncolourable system,

    2 ≤ gn + bh,             3 ≤ g(n+m) + bh.

Indeed every reference frame needs at least two gaps unless it
has a single one from the h rays satisfying all of (1). For the
second inequality count each gap twice if r ≥ 2. At two or more
gaps the three distinct incidences from §1 give at least three
units even with this truncation. A single gap again requires one
additional unit. Average these two pointwise requirements.

For example, without a ray capable of being the single gap, the
rays must give a **double covering** of frame space and n+m ≥ 25.
The integrated bounds alone are weaker than the known general
size bounds. The information retained by fixing a pole and varying
the spin can be much stronger.

## 5. Exact examples

The following frames use a quaternion (x,y,z,w), scalar last,
normalised before use. Their columns are the reference axes.
Indices count from zero in the example files after the header.
Run `python3 -B frames.py` here for checks in exact arithmetic.

| Example | Quaternion | Gaps with r in parentheses | Bases missing each label |
|---|---|---|---|
| Conway–Kochen 31 | (6,4,4,1) | 0 (3) | 1,1,1 |
| Conway–Kochen 31 | (10,5,3,2) | 15 (4) | 1,1,2 |
| Conway–Kochen 31 | (3,2,2,2) | 8 (1), 19 (2) | 1,1,1 |
| Peres 33 | (7,4,2,2) | 24 (4) | 1,1,2 |

In particular neither two distinct gaps nor four distinct gap
incidences can be required unconditionally.
