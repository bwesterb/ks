# Eleven bases through order thirty have at most one cubic ray per base

**Theorem, computer-assisted.** Suppose at most thirty distinct
real rays in dimension three have precisely eleven geometric bases.
Require every perpendicular pair and every geometric base. In an
uncolourable system, **each base has at most one ray of degree
three**. No criticality hypothesis is needed. The conclusion
holds even after discarding all rays outside the bases.

This strengthens [057m](057m-four-blockers.md) in two ways. The
third ray may have any degree, and may itself belong to another
base. In particular one can set **b = 0** throughout the counts
in [055e §3](../pentagon-types/055e-separated-targets.md).

Two angular observations do most of the work. For two nearly
parallel winners the loss in their joint probability is at least
linear in their separation. We prove this with the third moment
of a spherical square. Further apart, it suffices to bound the
winning length in **each quarter turn** around one winner.
Neither estimate requires discretising the orientations of both
winning frames.

## 1. Deleting the base

Discard rays outside the bases. Every ray is private or occurs
twice, by [027c](../zero-arcs/027c-nine-required.md). Call those
occurring twice centres. If a private ray had no extra neighbour
outside its base, we could colour the other ten bases by
[036](../frame-average/036-ten-bases-always-colour.md) and select
that ray if needed. Thus every private ray has degree at least
three.

Suppose two private cubic rays e₁,e₂ occur in a base E. Use E
as coordinate frame, with third ray e₃. Write x₁,x₂ for the
unique extra neighbours of e₁,e₂ respectively. Let B be the
remaining ten bases, keeping their rays and all perpendicular
pairs. In **every** colouring of B both x₁,x₂ must be selected.
Otherwise one could restore E by selecting the corresponding
cubic ray if necessary. There are two cases.

* **Private e₃.** Let y₁,…,yₘ be its extra neighbours. At
  least one must be selected, again by restoring E.
* **Centre e₃.** Let y₁,y₂ be its two mates in the other base D.
  Here at least one must be selected because e₃ must be zero.
  Otherwise E is already hit.

The x and y rays are distinct by uniqueness of the common
perpendicular of any two axes. Let e count the centres among
x₁,x₂ and z the centres among the y rays. In the private case
[031c, Rule B](../flat-continuation/031c-bases-and-ends.md) gives

    10 − (2 + e + m + z) ≥ 3,         e + m + z ≤ 5.              (1)

Indeed the first two side counts are one. In the centre case
z ≤ 2 suffices.

At a uniformly random direction a ray wins if its absolute
projection is greatest in any one of its bases in B. Ignore
ties. Measure probabilities in units of 10⁻⁷. Let J count the
event that both x rays win and at least one y wins. We compare
lower bounds from conflicts in B with geometric upper bounds.

## 2. Lower bounds from conflicts

Write w for the number of centres in B. Its order is 30−w, at
least 23 by [037b](../prescribed/037b-forced-one.md) since B
forces x₁ to one. Thus w ≤ 7. We have w ≥ 3 if e₃ is private
and w ≥ 2 otherwise.

We use [057m §4](057m-four-blockers.md) verbatim up to its (5).
That argument selects every centre winning somewhere and the
private winners in unhit bases. With no conflict this is a
colouring of B, which implies our event. The local bounds still
apply if e₃ changes from a centre to private. Deleting E and
keeping the remaining bases can only decrease the counts k
of [055d §3](../pentagon-types/055d-three-forced-winners.md).

In detail, let H have ten vertices for the bases of B and an
edge for each centre between its two bases. An edge has type
given by its endpoint degrees minus one in descending order.
Let U count disjoint base pairs without contact in B. The bound is

    J ≥ −98150 + 488280 w − Σ_edges S + 73990 U.                   (2)

The values S by type are

| 00 | 10 | 11 | 20 | 21 | 22 |
|---:|---:|---:|---:|---:|---:|
| 168280+2860(w−1) | 216910 | 293300 | 243650 | 327880 | 470320 |

A centre among x₁,x₂ must be an isolated edge of H. Any centre
mate would be forced zero on its eight remaining bases, impossible
by 027c. For w from three to seven the calculation of 057m, with
no restrictions from the y rays, gives the following minima on
the right of (2).

| w | Graphs | All | With an isolated edge |
|---:|---:|---:|---:|
| 3 | 4 | 931700 | 992670 |
| 4 | 7 | 1095140 | 1095140 |
| 5 | 14 | 1024730 | 1252860 |
| 6 | 26 | 1182450 | 1182450 |
| 7 | 45 | 1227690 | 1355060 |

As there, take U ≥ 2 for seven disjoint bases without a triple
assembled across three of them, and U ≥ 4 for eight. The
[checker](two_cubics.py) runs the old graph calculation with zero
joint upper bounds, so it reports the lower bounds directly.
Choosing zero designated y edges there is always allowed.

For w = 2 only the centre case applies. Two disjoint edges give
eight disjoint bases and U ≥ 4, so J ≥ **832090**. Two incident
edges give nine disjoint bases by omitting the common vertex.
These miss at least six contacts by
[057i](../frame-cliques/057i-nine-disjoint-bases.md), giving
J ≥ **888530**. In each calculation a triple across three of the
disjoint bases would need three centres at one vertex of H, since
E contains two private rays outside B.

### A saving when m + z = 5

This concerns only the private case, with e = 0 by (1). Here
k(e₃) = 5 in the original eleven bases. On any extra pair the
two k values sum to at most seven. Thus k(yⱼ) ≤ 2 there, and
k(yⱼ) ≤ 1 in B since it loses its contact with e₃.

Each private yⱼ saves at least 88940 by the private deficit
term discarded in 055d (3). Each centre yⱼ saves at least
47000 in S. Indeed at k ≤ 1 only two types are possible.
For 00 the restricted price is at most 98640 + 2860(w−1).
For 10 it is at most 152229 + 2860(w−1). These follow by the
substitution in 057m §4 into the table of 055d. As m ≥ 3,
this gives **J ≥ 931700 + 3·47000 = 1072700**.

## 3. Geometry of the two forced winners

Use unit representatives. By
[057j](057j-ten-bases-cannot-force-a-clifton-pair.md),
the two x rays have absolute inner product greater than 1/3.
Orient the axes and winners, and permute the first two if needed,
to write

    x₁ = (0,c,b),    x₂ = (d,0,f),    b = √(1−c²),    f = √(1−d²),
    0 < c ≤ d,       r = bf > 1/3.

In the event counted by J choose the sign of the direction p
so both x projections are at least a = 1/√3. Indeed opposite
signs would imply r ≤ 1/3. Then p₃ > 0, since otherwise

    p₁²+p₂² ≥ (1/c²+1/d²)/3 ≥ 2/(3(1−r)) > 1.

Use spherical area divided by 2π and denote this measure by μ.
In particular the full sphere has measure two. Write Xᵢ for the
event that xᵢ wins somewhere in B with **positive** projection.

### A cap restriction

Consider the direction v proportional to

    (d/(1+f), c/(1+b), 1).

Its angles to x₁,x₂ and e₃ are equal. Their common squared
tangent is

    R = (c/(1+b))² + (d/(1+f))².

Select x₁,x₂ and remove the 2+e bases through them, all distinct.
To extend while avoiding every y, it suffices to meet the
remaining 8−e bases independently using rays of squared height
above R/(1+R) at v. Indeed every y, and every neighbour of a
selection, has height at most this threshold since it is
perpendicular to one of e₃,x₁,x₂. Such an extension is impossible.
By [027e](../zero-arcs/027e-propagating-margins.md),

    R > 1/3199,        and R > 1/32 when e ≥ 1.                  (3)

Here the latter bound uses at most seven remaining bases.
In particular d ≤ 0.24 implies e = 0.

### Charging above a cutoff

Choose τ = 0.72 or 0.75. Above p₃ = τ we charge the horizontal
winners. For one y winning in one specified base, let A(τ)
bound its probability there in units of 10⁻⁷, counting either
sign of its projection. The bounds used are

    A(0.72) = 111003,           A(0.75) = 57547.                 (4)

These follow from the W₂,W₃ estimates of 057m §3 for a single
horizontal winner, using the directed evaluation below.
Define

    P(τ) = 10⁷ μ(X₁ ∩ X₂ ∩ {p₃ ≤ τ}) + 4 A(τ).

Thus the needed comparisons are

    J ≤ P(τ) + (m+z−4) A(τ)           if e₃ is private,
    J ≤ P(τ) + (z−4) A(τ)             if e₃ is a centre.         (5)

In the second line e₃ wins D above τ > 1/√2, so a winning y
must win in one of the z other bases.

## 4. Small coefficients by a cubic moment

Suppose d ≤ 0.24, hence both x rays are private. Their positive
winning sets are spherical squares, each of measure 1/3.
Let h = √((1−r)/2), the sine of half their separation. We claim

    μ(X₁ ∩ X₂) ≤ 1/3 − 0.41 h.                                  (6)

For the square X of a winner x take any unit u perpendicular to x.
Two moments, independent of the frame orientation, are

    C = ∫_X (p·x) dμ = (√2/π) atan(1/√2),
    B = ∫_X (p·x)(p·u)² dμ = 3C/16 − 1/(24π).

Indeed use height t along x and azimuth φ from a mate. For
0 ≤ φ ≤ π/4 the lower height is cos φ / √(1+cos² φ), and the
other seven octants of azimuth are symmetric. By quarter-turn
symmetry the squared transverse component averages to (1−t²)/2.
Integrating in t and putting s = tan φ gives

    C = (2/π) ∫₀¹ ds/(2+s²),
    B = (1/(2π)) ∫₀¹ (1+s²) ds/(2+s²)².

For the second integrand use 3/(4(2+s²)) minus one quarter
the derivative of s/(2+s²). In particular C > 0.276 and B < 0.039,
for example by the alternating arctangent series through degree
21 and 3.14159 < π < 3.14160.

Set u₀ = (x₁−x₂)/(2h), so its projections on x₁,x₂ are h,−h.
The cubic

    g(s) = 9s/4 − 27s³/16

has absolute value at most one on [−1,1], with extrema at
±2/3. By half-turn symmetry and ∫_X (p·x)³ dμ = C−2B, we have

    ∫_{X₁} g(p·u₀) dμ
        = h [(9/4−27h²/16) C − (27/16)(3−5h²) B]
        ≥ 0.41 h.

Indeed h² ≤ 0.24²/2. The integral on X₂ is its negative.
Subtracting the two integrals and bounding by the measure of
the symmetric difference proves (6).

### Removing the high cap

We have h ≥ √(c²+d²)/2 by the arithmetic-geometric mean.
By (3) and b,f > 0.97, also h > 0.0174.

The complement of a winning square is a union of four
hemispheres, one for each signed comparison with a mate.
Write n for the inward unit normal of a side and v = n·e₃ > 0.
The cap area lost to that side, in measure μ, is

    F(v,τ) = [ acos(v/√(1−τ²))
               − τ acos(τv/√((1−τ²)(1−v²))) ] / π,

with F zero for v²+τ² ≥ 1. Indeed at height t ≥ τ the length
where n·p < 0 is 2 acos(tv/√((1−t²)(1−v²))) until t = √(1−v²).
Integrate in t by parts. In particular F decreases with v.

For x₁ the four values of v take the form

    (b ± c sin α)/√2,    (b ± c cos α)/√2,      0 ≤ α ≤ π/4.

Let M(c,τ) bound the sum of F over the four sides, maximising
over the mate orientation α. Use the same rule with d for x₂.
The high cap has measure 1−τ, so (6) gives

    P(τ) ≤ 10⁷ [ τ−2/3−0.41h + M(c,τ)+M(d,τ) ] + 4 A(τ).         (7)

Taking the better cutoff on each coefficient rectangle gives
**min P(τ) ≤ 915631** by the evaluation in §6.

## 5. Larger coefficients by quarter turns

Suppose d ≥ 0.24. Take τ = 0.75. Use height t along **x₁**
and horizontal azimuth φ around that ray, zero toward e₃.
Choose its sense toward x₂. Put s = √(1−t²), L = π/2 and
η = atan(d/(fc)). For t ≥ a the necessary inequalities are

    e₃·p = bt + cs cos φ ≤ τ,
    x₂·p = rt + √(1−r²) s cos(φ−η) ≥ a.

Thus φ lies in [η−A,η+A] and avoids the open arc (−B,B)
modulo 2π, where

    A = acos((a−rt)/(s√(1−r²))),
    B = acos((τ−bt)/(cs)).

Clip each argument to [−1,1]. Clipping an impossible interval
may retain a point, harmless for area. The allowed set consists
of at most two intervals, with lengths

    u = [min(4L−B, η+A) − max(B, η−A)]₊,
    v = [−B − max(B−4L, η−A)]₊.

Within **any** interval of length L, x₁ wins in one specified
base on length

    w₀ = L − 2 acos(min(1,t/s)).

This follows from the fourfold symmetry of the two absolute
mate comparisons. Use w = w₀ when e = 0 and w = min(L,2w₀)
otherwise, allowing x₁ to be a centre. Within an interval of
length qL+j with q a nonnegative integer and 0 ≤ j < L,
the winning length is at most

    V(qL+j) = q w + min(j,w).

Apply the estimate to each component, and also to the two
original arcs separately. The total allowed length is at most

    min(V(u)+V(v), V(2A), V(4L−2B)).                              (8)

Integrate (8) from a to 1 with factor 10⁷/(2π), then add 4A(τ)
from (4). Here A without an argument denotes the half-angle.
We obtain

    P(0.75) ≤ 903948 if e = 0,        ≤ 956718 if e ≥ 1.

For the latter bound we use the cap restriction (3).

## 6. Directed evaluation

Run `python3 -B two_cubics.py` from this directory. The
[checker](two_cubics.py) uses integers, with angle bounds from
[three_sectors.py](../pentagon-types/three_sectors.py) in units
of π/16384. Its cosine comparisons use the alternating Taylor
bounds described in 055d. Round square roots out at scale 10⁹.

* For (4), divide [0,1] into 4000 height intervals, beginning
  the sum at τ and keeping intervals up to √(2/3). Use the same
  lower height for W₂,W₃ as in 057m, with intervals of width
  1/1024 in the squared smaller vertical component of the two
  mates. At each height use the largest width over the orientation
  bins, meaning the maximum of min(W₂,W₃), and count both signs.
* For (7), split c and d in steps of 0.005. Use their lower
  endpoints in the half-angle lower bound. Split sin² α in
  intervals of width 1/128. In each of the four normals use a
  lower bound on the vertical component, then round the first
  arccosine up and the second down. There are 1176 coefficient
  rectangles. The worst upper bound is at lower endpoints
  0,0.035 using τ = 0.72.
* For (8), split c,d in steps of 0.01 and t in steps of 0.001.
  The ranges c < 0.82 and d < 0.95 follow from c ≤ d and
  bf > 1/3. Discard a rectangle when its maximum r is at most
  1/3. For e ≥ 1 also discard when its maximum R is at most
  1/32. This leaves 3957 and 3793 rectangles respectively.
  The worst upper bounds are at lower endpoints 0,0.24 and
  0.24,0.24 respectively.

For (8) use the right endpoint for w₀. The shift η increases
with d and decreases with c. For an upper bound on A take
the largest r, since its cosine argument decreases with r for
t ≥ a. Round the numerator down using the upper endpoint of t.
Round the denominator up for a nonnegative numerator bound and
down otherwise. For a lower bound on B maximise its cosine
argument. For fixed t the derivative in c has sign t/b−τ.
For fixed c the derivative in t has sign τt−b. In either
variable the maximum is at an endpoint, so use four corners.
At zero denominators one may keep the full circle when the
numerator also vanishes, and use the sign limit otherwise.
Use upper lengths throughout (8).

## 7. Conclusion

In the private case with m+z ≤ 4 and e = 0, (5) gives J ≤ 915631
against 931700 from below. With e ≥ 1 it gives J ≤ 956718
against 992670. For m+z = 5 we have e = 0 and

    J ≤ 915631 + 111003 = 1026634 < 1072700.

In the centre case (5) saves at least 2·57547. Thus J ≤ 800537
if e = 0, and J ≤ 841624 otherwise. This suffices for w ≥ 3
and for two incident edges at w = 2. With two disjoint edges at
w = 2 we have z ≤ 1, since both y rays are in D. Even with
e ≥ 1 we get

    J ≤ 956718 − 3·57547 = 784077 < 832090.

All cases contradict the lower bounds. This proves the theorem.
