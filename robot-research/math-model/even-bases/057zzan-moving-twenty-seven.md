# Two parameters for the first even family

Consider the 27 rays of
[057zzam](057zzam-minimum-even-bases.md). With i read
modulo 9, the bases are

    Uᵢ = (Aᵢ,Bᵢ,Cᵢ),         Vᵢ = (Aᵢ,Bᵢ₊₂,Cᵢ₊₆).

**Theorem.** There is an elementary rotational example.
The labelled placements up to orthogonal maps are in
bijection with **all pairs of positive real numbers**
(a,b). For each pair the coordinates can be obtained
by one cubic equation and cross products. Every placement
has exactly 18 bases and 54 perpendicular pairs. It has
**45** zero-one colourings and **132** named proper
three-colourings.

Section 1 stands alone. The classification and counts
use integer polynomial and finite checks by
[even_patterns.py](even_patterns.py), run as in
[057zzam §5](057zzam-minimum-even-bases.md).

## 1. A direct construction by rotation

Put x = cot(2π/9), y = cot(4π/9), u = cot(3π/9).
All are positive, and

    xu + xy + yu = 1

by the cotangent sum formula since the three angles
sum to π. Take z to be the positive unit vector with

    z₁² = xu,      z₂² = xy,      z₃² = yu.

Let R rotate by 2π/9 about z, with the right-hand
convention. Use the three columns of Rⁱ as Uᵢ. These
rays are distinct. Their three positive axial heights
are different and each orbit has length nine.

For θ = 2kπ/9, Rodrigues' formula gives

    e₁·Rᵏ e₂ = (1−cos θ) z₁ z₂ − sin θ z₃.

For k from 1 to 8, vanishing is equivalent to
cot(kπ/9) = z₁z₂/z₃ = x, so k = 2. Similarly the
unique nonzero shifts from the second to the third
orbit and the third to the first are 4 and 3. Thus
all cross-orbit perpendicularities are precisely
the pairs in U and V.

For a pair in orbit j, orthogonality would require

    cos θ = −zⱼ² / (1−zⱼ²).

The first squared height exceeds 1/2 since x > 1
and u = 1/√3. The second is

    xy = cos(4π/9) / (1−cos(4π/9)) < 1/3

by the double-angle formula and cos(4π/9) = sin(π/18)
< 1/4. The third is smaller still. The required cosine
is therefore below −1 or strictly between −1/2 and 0,
neither possible at these nine angles. This finishes
the example by hand.

## 2. A global parametrization

Use the numerical labels, coordinate normalization and
cross products of [057zzam §4](057zzam-minimum-even-bases.md).
Reflections fixing the coordinate rays let us take
a,b > 0 independently. The residual simultaneous sign
change is invisible on rays, so no further ambiguity
remains.

Write h = 1+a². Use the cubic in c given by

    F = A c³ + B c² + C c + D,
    A = −h² − a²b²,
    B = ab(3a⁴ + a²b² + 5a² + b² + 3),
    C = −a²h(3b²h + 1),
    D = abh²(b²h + 1).

The raw cross products give

    v₂₂·v₂₁ = c²(a+bc) F.

Since the two factors preceding F are nonzero in
every placement, F = 0 is necessary. It suffices
for all the required perpendicularities. Exactly
six dot products corresponding to edges remain
nontrivial polynomials, with endpoint pairs

    (18,19), (21,22), (22,23), (24,25), (24,26), (25,26).

Each vanishes modulo F over the rational function
field in a,b. The checker multiplies by powers of
the leading coefficient only, which is safe at
every positive a,b.

The discriminant

    B²C² − 4AC³ − 4B³D − 27A²D² + 18ABCD

has 51 terms in a,b, all coefficients negative.
Thus F has exactly one real root, simple. It satisfies

    ab < c < b(a²+1)/a.

Indeed write c = b(a²(1+t)+t)/(a(1+t)). Multiplying
F by (a(1+t))³ yields a polynomial in t with positive
constant term and negative cubic term. A positive root
gives the claimed interval.

## 3. Why nothing degenerates anywhere in this quadrant

For each of the 297 pairs outside the required graph,
substitute this expression for c into the raw dot
product, clearing the positive denominator to the
power of its degree in c. Nonzero coefficients all
having the same sign prove nonvanishing throughout
a,b,t > 0. Only eight pairs remain undecided.

    (0,26), (1,23), (3,25), (9,26),
    (10,26), (18,24), (19,26), (20,21).

Every ray occurs in some proved nonzero product.
For every two rays there is a third required to be
perpendicular to one and proved nonperpendicular to
the other. These checks show that all 27 vectors are
nonzero and all rays distinct. Thus we do obtain a
placement for every positive a,b.

Finally, shift every subscript by one in U and V.
This permutes the labels and preserves the list, so
a placement with an extra pair gives placements with
every pair in its shift orbit extra. Every unordered
pair has an orbit of size nine. Indeed a nonidentity
shift has odd order and fixes no ray. The eight
undecided pairs cannot contain such an orbit.
Thus **no** extra pair occurs. The dual is bipartite,
so its line graph has no triangles besides the 18
listed ones.

The parametrization is genuine. The parameters a,b
are independently recovered as absolute coordinate
ratios of v₃ and v₅ in the first frame. The real root
and all the cross products vary smoothly in these
parameters. For instance a = b = 1 gives the unique
real root of

    5c³ − 13c² + 14c − 12 = 0.

The cubic is irreducible modulo 7. As an independent
check the script also verifies the distinctness and
exact perpendicularity graph for this point directly
by reduction modulo the cubic.

## 4. Counting colourings

A zero-one colouring is exactly a perfect matching of
the cubic dual. Choose one member of Uᵢ for each i in
turn, always avoiding previously used V indices.
The checker counts 45 results. Two disjoint matchings
as the first and second named colours prescribe the
third, since each basis has one remaining ray. There
are 132 ordered disjoint pairs, hence 22 proper
three-colourings up to colour permutations.
