# Generating caps through fifteen bases and perpendicular ones through fourteen

Take a ray-critical uncolourable family X of at most thirty distinct
real rays in dimension three. Impose every perpendicular pair and
all T geometric bases. For a unit pole p take the entire selection

    S(p) = {x in X with |p·x| > 1/√2}

using unit representatives. A selection generates X if repeatedly
adjoining rays of X perpendicular to two already known rays gives X.

**Theorem, partly computer-assisted.** Through T = 15 one such
ordinary cap can miss exactly one basis and **generate all of X**.
Through T = 14 there are **two perpendicular poles** each doing this.
Their selections are disjoint. Through T = 13 we can also require
the two missed bases to differ. The squared cosines within each
selection separately generate the full squared-cosine field by
[064b](064b-the-field-from-an-island.md).

This extends [064f](064f-generating-islands.md) using the stronger
closure theorem [107zzf](../two-hole-repair/107zzf-generation-at-fifteen.md).
It keeps the one-pole geometry in the earlier results about
[disjoint choices](../two-hole-repair/107zzg-disjoint-generating-selections.md).
A pole does not have to belong to X. Generating from the selection
requires the incidences, or instructions for taking successive
common normals.

## 1. How many different choices

Call a basis exceptional if every axis belongs only to it and has
degree three. Count cap selections missing exactly one basis and
with that miss nonexceptional. Each such selection generates X
through fifteen bases by 107zzf. The row at sixteen concerns the
miss condition alone.

| T | Area in millionths | Selections | Distinct missed bases |
|---:|---:|---:|---:|
| 12 | 513285 | 26 | 5 |
| 13 | 380359 | 19 | 4 |
| 14 | 269135 | 14 | 3 |
| 15 | 158780 | 8 | 2 |
| 16 | 49085 | 3 | 1 |

All areas and probabilities are strict lower bounds. Counts are
lower bounds. The table begins at twelve by
[056x](../base-types/056x-twelve-through-thirty.md).

Let e count exceptional bases. By
[107zze §2](../two-hole-repair/107zze-many-misses.md) each uses
six distinct rays, its axes and their unique outside neighbours,
and these groups are disjoint. Thus e ≤ 5. We have the improvements

    e ≤ 3 at T = 12,       e ≤ 4 at T = 13,14,15,16.

Indeed after deleting j exceptional bases with all 3j axes we have
T−j bases on N−3j rays. Exactly 6j perpendicular pairs have been
removed. The pair bounds for 15 and 18 rays are 28 and 36 by
[104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md).

* At twelve bases N = 30 by
  [087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
  With j = 4 there are at most 36+24−36 = 24 extra pairs, those
  outside bases. At thirteen bases j = 5 requires N = 30 and
  gives at most 28+30−39 = 19. Both contradict the lower bounds
  26 and 21 respectively, by [046b](../winner-backup/046b-sinks-and-candidates.md)
  in the flat case and [046g](../winner-backup/046g-extra-pairs-with-high-rays.md)
  with any higher multiplicity.
* At fourteen bases use the bound of four even for private
  triples of arbitrary degrees in 064f §2.
* At fifteen or sixteen, j = 5 would leave at least ten bases
  and hence thirty pairs on fifteen rays.

Let a be the area of poles missing just one basis, with uniform
projective probability. Let b be the part of that area for which
the miss is exceptional, and put g = a−b. We use

    a > (574874,462477,351253,240898,131203)/10⁶ in order of T,
    b ≤ eF,         F = 0.020529465.

The first line is [039b](../islands/039b-more-bases.md). For the
second, the three contacts of a missed exceptional basis must all
be in S(p). Otherwise we can repair it at an axis with unselected
contact. In the coordinates of the miss, |pᵢ| ≤ 1/√2, so the two
terms of the product with any such contact have to agree in sign
to beat 1/√2 in absolute value. Thus the contacts confine all
these poles to one of four sectors, fixing the three blockers.
Their combined area is at most F by the slice bound of
[038](../islands/038-sharp-island-area.md). This bound applies to
the whole bad event for a given basis even if the remaining
selections vary.

Every individual selection with a unique miss also has area at
most F, by fixing one selected blocker on each missed axis. Every
basis misses on area δ = 3/√2−2. Divide the lower bound on g by
F and by δ for the two counts.

## 2. Two poles at right angles

Write M for the number of missed bases, D for the set of poles
counted by b, and G for the set counted by g. By uncolourability
M ≥ 1 and hence

    1_G = 2−M + Z − 1_D,        Z = max(0,M−2),
    ∫ Z = x = a−2+Tδ.

The degree-two spherical harmonic part of M vanishes since each
basis is orthonormal. Apply the addition theorem as in
[039g §1](../islands/039g-two-perpendicular-poles.md). The squared
norm of the degree-two part of 1_G satisfies

    E₂ = 5 ∫∫ (Z−1_D)(p)(Z−1_D)(q) P₂(p·q) dσ(p)dσ(q)
       ≤ 5(x² + xb + b²).

The cross term costs only xb because P₂ ≥ −1/2. For a uniform
perpendicular pair p,q use the indicator inequality in 039g §2,
valid for any measurable projective set. It gives

    P = Pr(p,q ∈ G)
      ≥ g² − 0.2825 g(1−g) − (0.4941−0.2825) E₂.

For different misses subtract 0.154g, by
[039h](../islands/039h-same-failure.md) applied within each gap.
The two lower estimates increase with a and decrease with b over
the relevant ranges, so the endpoints above suffice.

| T | P in millionths | Unordered pairs | Different misses in millionths | Unordered pairs with different misses |
|---:|---:|---:|---:|---:|
| 12 | 185873 | 19 | 106827 | 11 |
| 13 | 65850 | 7 | 7275 | 1 |
| 14 | 2792 | 1 | — | — |

The selections are disjoint by Bessel's inequality. Each
selection occupies one island. Indeed all other rays have a
selected neighbour, so requiring just the selected rays suffices
and gives a projectively convex intersection as in
[038b](../islands/038b-touching-islands.md). By
[038e](../islands/038e-diameter.md) the second pole lies in any
fixed island with conditional probability at most 1/4. Thus an
unordered pair of selections accounts for at most 2F/4.

## 3. Prescribing a direction

At T = 12 **every direction u**, even external, is contained in
some generating cap with one miss. Use the probability density
3(u·p)². Every basis still has miss probability δ and the loss
for failing to select u is 1/(2√2), by
[039e](../islands/039e-every-direction.md). The mass of D is at
most 3eF. Thus the mass of poles in G selecting u is at least

    2 − 12δ − 1/(2√2) − 9F > 0.

More generally through fifteen bases write t for the number
omitting u. Let h count exceptional bases among these whose three
contacts are all nonorthogonal to u. One generating cap with a
unique miss contains u whenever

    (2t/13−1) < (1−hF/(1−1/√2))^(3/2).

Indeed use [107zzh](../two-hole-repair/107zzh-a-cap-through-the-prescribed-ray.md).
Its pole selects u and the expected number of misses is below
2t/13 for t positive. A contact perpendicular to u cannot be
selected. In uniform projective measure |u·p| is uniform on [0,1].
The new density is proportional to √max(0,|u·p|−1/√2).
Consequently the largest possible mass of a set of uniform area
hF is obtained on [1−hF,1] and equals one minus the right side
above. Subtract this from the lower bound on single misses.
For example every u with t ≤ 10 qualifies even at h = 4, and
t ≤ 11 works at h ≤ 3. Equality in the criterion also suffices,
covering t = 13 when h = 0.
Further prescriptions from [107zzi](../two-hole-repair/107zzi-generation-through-a-prescribed-ray.md)
are for general independent choices.

Run `python3 -B generating_caps.py` here for the
[rational comparisons](generating_caps.py).
