# At eleven bases through thirty rays no private base has three cubic rays

**Theorem, computer-assisted.** Let G be the perpendicularity graph
of at most thirty distinct real rays in dimension three. Require all
perpendicular pairs and all geometric bases. If G has exactly eleven
bases and is uncolourable, every base consisting of three private
rays contains a ray of degree at least four.

Here a private ray occurs in one base. The other rays occurring
in bases all have multiplicity two by
[027c](../zero-arcs/027c-nine-required.md). No assumption of
ray-criticality is needed.

The key new estimate concerns **three simultaneous winners** with
a geometric restriction coming from the deleted base. It gives an
upper probability of 0.054 for three private winners and 0.078 even
if all three occur more than once. We compare this with the conflict
mass in the remaining ten bases.

## 1. Three forced ones on the same ten bases

Suppose a private base A consists of three rays e₁,e₂,e₃ of degrees
at most three. Delete A, including its rays, and discard any rays
in no base. The resulting graph B on n ≤ 27 rays has exactly ten
bases and is colourable by
[036](../frame-average/036-ten-bases-always-colour.md).

Every eᵢ must have an extra neighbour xᵢ in B, since otherwise
we could restore A by selecting eᵢ and setting discarded rays
to zero. This neighbour is unique, and in **every** colouring
of B all three xᵢ must be selected by the same extension argument.
This is the simultaneous version of the deletion in
[058 §4](../neighbourhood-types/058-deleting-a-closed-neighbourhood.md).
The xᵢ are distinct because the common normal of eᵢ and eⱼ lies in A.

Now n ≥ 23 by [037b](../prescribed/037b-forced-one.md).
Every neighbour of any xᵢ in B is private, since at least nine of
the ten bases must miss a forced zero by 027c. By the full-base
part of [057d](../type-costs/057d-virtual-contact.md) we have

    |xᵢ·xⱼ| > 1/3   for all i ≠ j,          xᵢ·eᵢ = 0.            (1)

All representatives in dot products are unit vectors.

## 2. A sector estimate

Take p uniform on the sphere and call a ray a winner in a base
when its absolute inner product with p is largest. Ignore all
ties of probability zero. Write J for the probability that
each xᵢ wins at least one of its bases, and h for the number
of xᵢ that are shared. We claim

    10⁷ J ≤ 180000(3−h) + 260000 h.                              (2)

The proof of (2) uses only (1) and the winning conditions.

### A unique sign pattern

Given a simultaneous win, orient each xᵢ toward p, so its
projection is at least 1/√3. Two such rays have inner product
at least −1/3 by resolving along and across p. By (1) all
three pairwise inner products are positive. Thus the orientations
are unique up to simultaneous reversal. If no such orientations
exist there is nothing to prove.

In the coordinate system A each pair of xᵢ has just one
common nonzero coordinate. Choose signs of the axes so that
all those coordinates are positive. Then **each coordinate of p
is positive**. Indeed suppose pᵢ ≤ 0. Let b,c be the ith
coordinates of the two xⱼ with j ≠ i. The two other coordinates
of p have sum of squares at least

    (1/(1−b²) + 1/(1−c²))/3 ≥ 2/(3(1−bc)) > 1

because bc > 1/3. This is impossible. The choice of p up to sign
means we use spherical area divided by 2π in this octant.

### Use only the corresponding winner in each sector

Split the positive octant by which coordinate pᵢ is greatest.
On this sector keep only the condition on the winner xᵢ.
Write t = pᵢ, r = t/√(1−t²). Necessarily

    1/√3 ≤ t ≤ √(2/3).

The lower bound uses maximality and the upper bound uses
xᵢ perpendicular to eᵢ. At height t, use azimuth in the plane
perpendicular to eᵢ. The area element is dt times the azimuth
element. Two bounds on the allowed azimuth length are

    W₁ = π/2 − 2 arccos(min(1,r)),
    W₂ = 2 arccos(1/√(3(1−t²))).

For W₁ the other two coordinates are nonnegative and at most t.
For W₂ the azimuthal distance from xᵢ has cosine at least
1/√(3(1−t²)). At a shared ray we use just min(W₁,W₂).

For xᵢ private, orient its mates as c eᵢ + d u and d eᵢ − c u
with u a transverse unit vector perpendicular to xᵢ, and
c ≥ d ≥ 0, c²+d² = 1. Denote the signed azimuth from xᵢ toward u
by θ, so |θ| ≤ π/2. Winning implies

    cos θ ≥ rc + d sin θ,          cos θ ≥ rd − c sin θ.

These give upper and lower bounds on θ respectively, since
cos(θ+arctan d) ≥ rc/√(1+d²) and
cos(θ−arctan c) ≥ rd/√(1+c²). Thus a third bound on length is

    W₃ = [ arccos(rc/√(1+d²)) + arccos(rd/√(1+c²))
            − arctan d − arctan c ]₊.

Take zero if either arccosine argument exceeds one.

### Numerical details

[three_sectors.py](three_sectors.py) uses 500 equal height
intervals on [0,1], keeping those that meet the required range.
Use the upper endpoint for W₁ and the lower endpoint for W₂,W₃.
For W₃ split d² in [0,1/2] into intervals of width 1/128. In
each arccosine argument and each subtracted arctangent use its
minimum on this interval. Use the largest resulting bound in
place of W₃. All these arguments have rational squares.

Round angles out in units π/1024, replacing arctan a by
arccos(1/√(1+a²)). To compare with the grid, tabulate cos²
on [0,π/2] at scale 10¹⁴. Use the alternating Taylor bounds
for cosine through degrees 18 and 16 and
3.1415926535 < π < 3.1415926536. The lower bound is clipped
at zero before squaring. For the upper bound use the lower
angle and for the lower bound use the upper angle.

Sum the smaller length bounds for each height interval. The
private and shared sums in grid units are 17865 and 26406.
Multiplying by 10⁷/(2048·500) gives upper bounds 174463 and
257872 after rounding up. Summing over the three sectors
proves (2).

## 3. Conflict mass on B

Compute every count below in B. Call a shared ray a centre.
Write w = 30−n for their number and a = 30−2w for the number
of private rays. We have 3 ≤ w ≤ 7. Let m be a ray's extra
degree, q the number of its centre extra neighbours and z its
number of centre mates in its bases. Set k = m+q+z.

The hypotheses for the local estimates of
[042c](../three-bowties/042c-marked-comparisons.md) and
[040d](../turn-count/040d-multiple-centre-mates.md) hold.
Indeed, in G we have k ≤ 5 at private rays, k ≤ 4 at centres
and k values summing to at most seven across an extra pair,
by the frame rules as in
[031](../flat-continuation/031-endpoint-capacities.md).
Here deleting A only decreases k, and leaves every other
base unchanged. Discarding unused rays is harmless throughout.

Use the winners, marked comparisons, reserves and transfers of
042c, with the harmonic corrections of 040d. Select every centre
winning at least once, then the private winners in unhit bases.
This always hits every base. If the selection has no conflict
then it is a colouring, so all three xᵢ win. Therefore the
usual comparison bound applies after adding 10⁷ J to its
right side. In particular with U counting disjoint base pairs
without contact and ℓ counting centres with k ≤ 2,

    10⁷ ≤ 10⁷ J + 78750 + 15850 U
           + 289060 a + 44920 Σ_private(m−2)
           + 5720 binom(ℓ,2) + Σ_centres T.                         (3)

Here the diagonal term is 3000·10·21/8 for ten bases.
Equation (3) follows from 040d §§1–3 before substituting the
number of extras. We discard the nonpositive term
−88940 Σ_private(2−m)₊. The only other exceptional private
cost, 5720 at m = 3 and q = 2, is needed at most once per pair
of centres with k ≤ 2, since there is just one common normal.
The argument therefore applies also to w > 4.

For clarity the T table is copied below. Index by the numbers of
centre mates in the two bases in decreasing order, then by m.
Lists within cells give increasing q starting at zero.
These are the transferred costs in 042c §3 and 040d §2, including
the temporary 3100 deduction per private extra neighbour at k = 4.

| Type | 0 | 1 | 2 | 3 | 4 |
|:---|---:|---:|---:|---:|---:|
| 00 | 15750 | 233400,247000 | 437800,449400,467500 | 542820,575300 | 627600 |
| 10 | 197149 | 374400,396000 | 531350,562400 | 596000 | |
| 11 | 307000 | 517900,538500 | 589900 | | |
| 20 | 307000 | 468250,470000 | 601480 | | |
| 21 | 459000 | 597400 | | | |
| 22 | 650000 | | | | |

For type 22 use the bound in
[055c §4](055c-ten-bases-cannot-force-a-clifton-pair.md).
There are four fixed blockers, no extra neighbour and no transfer
or variance correction. Discarding the entire turn reward is valid.

## 4. Counting the centres

By the contact identity of 055c §5,

    Σ_private m = 90−2w − Σ_centres(z+3m+q) − 2U.

Each disjoint pair supplies at most one contact. An extra pair
supplies as many contacts as the product of its multiplicities,
and a pair of centres sharing a base supplies one contact between
their two other bases. These facts give the identity directly.

Use (2), discard (15850−2·44920)U, and allow 17160 per centre
with k ≤ 2 for the binomial term, since ℓ ≤ 7. A terminal centre
has type 00 because all its neighbours are private. Define

    S = T − 44920(z+3m+q) + 17160[k ≤ 2] + 80000[type 00].

The last summand covers the increase in (2) for each terminal
centre. Substitute a = 30−2w in (3). We require

    Σ_centres S ≥ 826690 + 488280(w−3).                            (4)

Maximising in each row of the table gives

| Type | 00 | 10 | 11 | 20 | 21 | 22 |
|:---|---:|---:|---:|---:|---:|---:|
| Maximum S | 265440 | 216910 | 293300 | 243650 | 327880 | 470320 |

Make a simple graph with a vertex for each base of B and an
edge for each centre between its two bases. Its maximum degree
is three. An edge has type given by its endpoint degrees minus
one. There are no triangles since a third base containing two
mates from a common base would coincide with it.

* At w = 3 only the first four types are possible. If type 11
  occurs, the three edges form a path, so the two others have
  type 10. Otherwise every S is at most 265440. In both cases
  the sum is below 826690.
* At 4 ≤ w ≤ 7 at least four edges have type other than 22.
  Indeed, if a type 22 edge exists, its two endpoints and the
  four edges incident to them besides it use five edges with
  four distinct outer vertices. At most two edges remain.
  At most one additional vertex can reach degree three, since
  two such vertices would require both remaining edges to join
  the same pair of outer vertices. Thus at most two edges have
  type 22. For w = 5 there is only one, and for w = 4 there
  is none. This proves the claimed count.

In the latter range the sum is at most

    4·327880 + (w−4)·470320 < 826690 + 488280(w−3).

This contradicts (4) and proves the theorem.

For the new computation run `python3 -B three_sectors.py` from
this directory with assertions enabled. The argument uses the
earlier computer-assisted results cited above.
