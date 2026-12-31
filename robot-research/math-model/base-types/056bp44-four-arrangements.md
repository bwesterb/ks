# All four arrangements at a shared ray

Let A,B be two distinct orthonormal bases sharing X in real
dimension three. Take four more bases, disjoint from A,B and
from each other. Every pair of disjoint bases must have a
contact, a perpendicular ray pair across them. Suppose none
of the four uses X, meaning none of their members is
perpendicular to X.

**Theorem.** Up to relabelling and an orthogonal transformation
there are **exactly four** arrangements. The nearest squared
cosine between the two pairs in A,B off X is respectively
9/10, 4/5, 1/2 or 2/3. None admits a seventh disjoint basis in
contact with all six. Extra orthogonal triples are unrestricted.

Thus for seven bases with just one intersecting pair and
all other pairs in contact, at least **two** of the other
five must use X. In particular at most 18 different ray pairs
witness the 20 contacts, and X has degree at least six in
the ray graph.

The classification is by hand. The seventh-basis test below
uses only a few integer cross products. It removes the extra
hypothesis in [056bp43](056bp43-four-bases-at-a-shared-ray.md)
for this test, and accounts for three more arrangements at
equality.

## 1. Opposite pairs

Use the matching in 056bp43 §1 and the normal form at the
start of §2 there. The axes of A are the coordinate axes,
with X third. The other rays of B are (1,h,0) and (−h,1,0),
h positive. Put D = 1+h² and U(t) = t + 1/t. Write x,y,z,w
for the four positive magnitudes, with the first and third
bases unrotated at x and −z, and the second and fourth
rotated by 90° at y and −w. The quarter-turn cycles the
magnitudes to w,x,y,z.

The contact between the bases at x and −z must be on the
two P rays, the two Q rays, or the two R rays. In the
notation of 056bp43 this gives respectively

    P   xz = 1,
    Q   xz = 1/D,
    R   (1+x²)(1+z²) = h² xz (1−xz).

Likewise for y,w. In R one has 1/D < xz < 1 and h > 1.
For the first inequality use
1 + x² + z² + x²z² > 1 on the left. Interchanging A,B
interchanges P and Q, preserving R since P and Q are the
rays hit by A and B. It preserves h since the squared
cosine between the targets is 1/D. Thus if either pair is
P or Q one may assume the pair x,z is P.

The dot products in 056bp43 §2 give the following exact
choices for each consecutive step x to y, read cyclically.
Let λ be the positive root of λ²−hλ−1 = 0.

    I     y = Lx,   L in {h,λ},
    II    hx = U(y),
    III   y = hx/(1+D x²).

Every ratio y/x is at most λ, and II and III have ratio
strictly below h. We will use

    h² < hλ < D < λ²,

since λ = h + 1/λ.

## 2. Mixing the opposite types is impossible

Suppose x,z have type P. Step III from x would give

    z/y = (D + 1/x²)/h > λ.

Thus neither x nor z can start III.

If y,w have type Q then the two steps beginning at y,w
have product of ratios D. If either is II or III the product
is below hλ. If both are I the product is one of h², hλ
and λ². All are impossible.

Now suppose y,w have type R. By the propagation argument
of 056bp43 §2, step I or III from a member of an R pair
forces III at its successor. This uses only the R equation
for the pair containing the starting member. Both steps
beginning at y,w must therefore be II, giving

    hy = U(z) = U(x) = hw.

At least one step beginning at x,z is II, since two steps
I would give yw ≥ h² > 1. Say hx = U(y). Combining with
hy = U(x) gives x = y, hence x = y = w. Substitution of
hy = U(y) into R gives y² = 1/2 and h = 3. Now z = 2y
cannot step to w = y by either I or II.

## 3. Equal opposite types

Two R pairs give h = 3 and x = y = z = w = 1/√2 after
interchanging A,B if necessary, by 056bp43 §2. For two
P pairs, z = 1/x and w = 1/y, and every step is I or II.

**Opposite steps II.** Say x and z start II. Then
hx = U(y) = U(w) = hz, so x = z = 1. A step I at y
would give z ≥ hy = 1+y² > 1. Hence hy = U(z) = 2.
This gives y = w = 1 and h = 2.

**Two adjacent steps II and no opposite steps II.** Put the
II steps at z,w. Then h/x = U(y) and h/y = U(x), so
x = y and h = 1+x² > 1. A step I from x to y is impossible.

**One step II.** Put it at z. Write y = Lx. Now h/x = U(y)
gives hL = 1+y² > 1, so h > 1/√2 by the formula for λ.
The two ratios on the I steps beginning at y,w have product
one. Since hλ > 1, this forces h = 1 and both ratios equal
one. But y = z is incompatible with hz = U(w) = U(y).

**All steps I.** Each opposite pair of ratios has product
one. Either every ratio is h = 1, giving all magnitudes one,
or h = 1/√2 and each opposite pair contains h and λ = √2.
Rotate cyclically to h,h,λ,λ. The magnitudes are then
√2, 1, 1/√2, 1.

This gives four possibilities including the R case. The
nearest squared cosine off X is max(1,h²)/D, distinguishing
all four.

## 4. Examples and the seventh-basis test

Use integer coordinates with the diagonal metric in the
table. In each row take the coordinate axes as A, with X
third, and the first mate of X in B to be (1,b,0). Take
the four P rays in order as

    (0,1,1), (1,0,−1), (0,k,−1), (1,0,1).

For each P take Q to be the common perpendicular of P and
its B target, alternating between the first and second mate
of X starting with the first. Complete by the common
perpendicular of P and Q.

| h | Metric | b | k | Geometric triples | Seventh candidates |
|---|---|---:|---:|---:|---:|
| 3 | (2,2,1) | 3 | 1 | 6 | 24 |
| 2 | (1,1,1) | 2 | 1 | 8 | 24 |
| 1 | (1,1,1) | 1 | 1 | 8 | 28 |
| 1/√2 | (2,1,2) | 1 | 2 | 8 | 42 |

A seventh disjoint basis contacting all six must use X by
the matching bound. Hence it has one horizontal member H
in X⊥ and two oblique members. By direct products H can
hit at most two of the twelve rays in the four further
bases. Indeed if it hits any ray r there it is determined
as the common perpendicular of X and r. Checking those
twelve choices suffices.

* If H hits none, some oblique member v hits rays in two
  of the four bases. This gives v as their common normal,
  H from v,X and the last member from v,H.
* Otherwise take H from a horizontal hit. There must also
  be an oblique hit, which together with H gives one
  oblique member and so determines the entire basis.

[The short checker](four_shared.py) verifies the four
examples and enumerates these candidates, retaining only
those disjoint from all six bases and merging repetitions
without regard to slot order. None contacts all four
further bases. Run with assertions enabled.

```sh
python3 -B four_shared.py
```
