# Three pairs of normals with rational slopes

Use an arbitrary orthonormal frame F in real three-space. In each
coordinate plane take **one perpendicular pair** of non-axis rays
of rational slope in that frame. Impose every perpendicular pair
in a finite ray family and any list of required orthogonal triples.

**Theorem, by hand.** In an uncolourable family some required
basis other than F avoids all six chosen rays. There is no
arithmetic restriction on the other rays in the family.

This extends the bisector result in
[100](100-six-bisectors.md). We give a sufficient condition
also valid for some nonrational slopes. The argument uses
two-plane propagation when choosing leaves by reduction alone
would allow a perpendicular pair.

## 1. Coordinates and reductions

Write the six rays in three pairs

    X = (0,1,x),   X′ = (0,−x,1),
    Y = (y,0,1),   Y′ = (1,0,−y),
    Z = (1,z,0),   Z′ = (−z,1,0).

Suppose all required bases except possibly F contain one
of the six. As in 100 add F, the six rays, and the bases
formed from each pair with its axis. It suffices to colour
this enlarged list, imposing every perpendicularity.
Other required bases through one of the six have two
**leaves**, each with all coordinates nonzero. The only
directions in its perpendicular plane with a zero coordinate
are its axis and its primed or unprimed partner.

Take a valuation v of the reals extending the dyadic
valuation, as in [069 §1](../valuations/069-monsky-at-the-angles.md).
Use v(0) = ∞. In reducing a ray, divide by a coordinate of
minimum valuation and pass to the residue field. A nonzero
inner product after reduction certifies a nonzero real inner
product. Change any slope t to −1/t by exchanging partners
so that v(t) ≥ 0. Relabelling axes also permits this exchange.

For a rational slope t either v(t) ≥ 1 or t is a unit with

    v(1+t²) = 1,

since both numerator and denominator are odd in the unit
case and their squares are 1 modulo 4. We prove the more
general assertion under the following conditions.

* For each unit slope t require L(t) = v(1+t²) > 0.
* For every nonunit slope s and unit slope t require
  2v(s) > L(t).

These include all rational slopes. When all three are units
apply [100 §1](100-six-bisectors.md) directly, since reduction
kills all three generators of its ideal.

Relabel so that x is a nonunit and the units, if any, are
last in the order x,y,z. In each case **choose e₁,Y′,Z**.
They are mutually compatible and meet the four added bases.
It remains to choose leaves at X,X′,Y,Z′.

## 2. A way to combine two planes

We use the following observation on two distinct planes
through the origin with nonorthogonal normals. Each carries
a finite list of perpendicular pairs. Suppose some leaves
have been designated unacceptable.
In every pair with such a leaf prescribe the opposite one.
Close these prescriptions under projection onto either plane
whenever the projection belongs to a listed pair. Suppose all
the prescribed and reached rays are acceptable and mutually
compatible. Then the pairs can be filled independently of any
other planes using only acceptable rays.

Indeed a leaf perpendicular to any reached ray has its partner
reached, by projection. A zero projection
would make the normal of one plane belong to the other,
contrary to hypothesis. Hence any pair still unhit has
both leaves compatible with all reached rays. Fill each such
pair by the leaf of greater absolute inner product with a unit
common line H, taking unit leaves and breaking ties arbitrarily.
The absolute inner products are at least 1/√2. Two perpendicular
choices would force equality and would span H, so both planes
would contain both choices. Within one plane the perpendicular
partner is unique and the same pair is filled just once. This
is the two-plane argument of
[064zh](../island-skeleton/064zh-exact-extension-by-projection.md).

## 3. No unit slopes

The four remaining normals fall in two groups by reduction

    X, Z′  at e₂,       X′, Y  at e₃.

In each group call a leaf acceptable if its reduction has
nonzero first coordinate. A leaf failing this test reduces to
the only other available axis, e₃ in the first group or e₂ in
the second. Its partner therefore reduces to e₁. Projections
in the group preserve reduction to e₁. Indeed each normal
reduces to a coordinate vector perpendicular to e₁ and its
squared norm is a unit, so the projection formula reduces
to the corresponding coordinate projection.

Thus in each group all reached rays reduce to e₁. Apply §2.
Across the two groups the dot product of acceptable leaves
reduces to just its nonzero first term. All three original
choices e₁,Y′,Z reduce to e₁ and are compatible with all
acceptable leaves. This finishes this case.

## 4. Only z is a unit

Write L = L(z). At X the leaves in a pair have the forms

    (a,−x,1), (a′,−x,1),      aa′ = −(1+x²).

Take one with v(a) ≤ 0. At Z′ choose (1,z,b) with 2v(b) ≥ L
since the two b values have product −(1+z²). With the first
coordinate scaled to one the chosen leaves at X reduce to
(1,0,u) for some u, those at Z′ to (1,z̄,0). Here z̄ denotes
reduction. Also e₁,Y′ reduce to e₁, and Z reduces to
(1,z̄,0). This proves all required compatibilities among these
choices except for Z with a leaf of Z′ and leaves in the same
plane. The former inner product is 1+z². In one plane,
perpendicular leaves are partners.

Use §2 for the remaining two planes. Parametrise their leaves
by the first coordinate d with second coordinate one.

| Normal | Leaf | Product dd′ for a pair |
|---|---|---|
| X′ | (d,1,x) | −(1+x²) |
| Y | (d,1,−yd) | −1/(1+y²) |

Require

    v(d) ≤ 0,                 v(d+z) ≤ L.                       (1)

The first condition gives reduction (1,w,0) after scaling,
hence compatibility with e₁,Y′ and all chosen X leaves.
The second gives compatibility with Z and all chosen Z′
leaves. For unit d the added term bx or −byd has valuation
strictly above L. For v(d) < 0 the d term itself dominates.

The partner of any leaf failing (1) either reduces to e₁ or
has parameter d′ satisfying

    v(d′−1/z) > L.                                                (2)

Indeed a positive valuation forces a negative one in its
partner. If v(d+z) > L then d is a unit, and v(dd′+1) > L
in both rows by the hypotheses on x,y. This gives (2).

Projection preserves reduction to e₁ as in §3. It also
preserves (2). For a unit parameter, projection from the
first row to the second, and conversely, sends d to

    (d−xy)/(1+y²),           d(1+x²)/(1−xyd),

respectively. Both changes have valuation greater than L.
Every parameter satisfying (2) is acceptable because
v(1/z+z) = L. Two arrivals satisfying (2) have inner product
equal to 1+1/z² up to a change of valuation greater than L,
including the product of their third coordinates. The leading
value has valuation exactly L. Arrivals reducing to e₁ are
compatible with both kinds by reduction. Thus §2 applies.

## 5. Both y and z are units

At Y select a leaf (1,b,−y) with 2v(b) ≥ L(y). At Z′ select
(1,z,c) with 2v(c) ≥ L(z). These choices exist by the products
in the corresponding pairs. Across the two labels, including
the retained Y′ and Z, the reduced inner products are one.
Against the retained normal of the same label the product
is 1+y² or 1+z².

At X and X′ write the leaves as

    (a,−x,1),            (a,1,x),

respectively. In either plane aa′ = −(1+x²). Choose v(a) ≤ 0,
requiring also

    v(a−y) ≤ L(y)  at X,        v(a+z) ≤ L(z)  at X′.             (3)

If either parameter has negative valuation, take that one.
Otherwise both are units. They cannot both violate the
applicable inequality in (3). For example this would imply
v(aa′−y²) > L(y), whereas aa′−y² = −(1+y²)−x² has valuation
L(y). The other case uses z² in place of y².

A choice at X has inner products a−y and a−y−bx against Y′
and the chosen leaves of Y. Both are nonzero since v(bx) > L(y).
Against Z and leaves of Z′ it gives a−xz and a−xz+c, nonzero
by v(a) ≤ 0. At X′ the corresponding products are a−xy,
a−xy+b, a+z and a+z+xc, all nonzero by the same comparisons.
Two choices in the opposite planes of X and X′ have product
of their first coordinates as inner product. All chosen leaves
have nonzero first coordinate.

In every case the resulting independent set meets all required
bases. Restricting it back to the original rays gives the
colouring and completes the proof.
