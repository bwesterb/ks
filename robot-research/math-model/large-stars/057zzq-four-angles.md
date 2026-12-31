# The sharp angle for four contacts at two bases

Take perpendicular unit vectors x and y. Complete them to two
real orthonormal bases in dimension three,

    (x,u,v),          (y,w,z).

Let p,q,s,t be four **distinct** unit rays with

    p ⟂ u,       q ⟂ v,       s ⟂ w,       t ⟂ z.

All references to overlaps below use unit representatives.

**Theorem, hand proof.** Some pair among p,q,s,t has absolute
inner product **strictly below** μ, where

    27μ³ + 63μ² + μ − 27 = 0,       μ = 0.5795929846… .

Here μ is the positive root. This is sharp as a supremum.
There is no assumption excluding further incidences.

In particular the four forced ones of the exceptional matching
partition of [072c](../rigid-pieces/072c-splitting-rigid-pieces.md)
must include a pair this far apart. The four cannot lie in an
open cap of radius 30°. In a minimum-cardinality uncolourable
system, **all** the forced ones of the large group must
simultaneously fit in an open cap of radius 45°, by §5.

## 1. A family of inequalities

Orient the four rays arbitrarily and let G be their Gram
matrix in the displayed order. For every λ in [0,1] the
following matrix Q is positive semidefinite. Its diagonal
is one and its off-diagonal entries are

    −(1−2λ²) Gᵢⱼ      within either pair (p,q) or (s,t),
    −λ Gᵢⱼ             across the two pairs.

To see this take arbitrary coefficients a,b,c,d and write
P = ap+bq, S = cs+dt. We have

    p · q = (p · x)(q · x),     s · t = (s · y)(t · y),

by the two bases. The contribution from the first two
coordinates in the quadratic form thus equals

    |P|² − 4(1−λ²) a(p · x) b(q · x)
          ≥ |P|² − (1−λ²)(P · x)².

There is the analogous bound at S,y. The cross term is
−2λ P · S. Resolve in the orthogonal coordinates x,y and
the third axis. The first coordinate gives
(λ Pₓ−Sₓ)², the second gives (Pᵧ−λ Sᵧ)², and the third
gives a nonnegative form since λ ≤ 1.

At λ = 1/2 we obtain G ≤ 3I. Equivalently

    (p · h)² + (q · h)² + (s · h)² + (t · h)² ≤ 3

for every unit vector h. This proves the 30° cap assertion.

## 2. A nearly coincident pair

Suppose all six absolute inner products are at least
m = μ. We have 0.579 < m < 0.580 by substitution.
The three inner products in any triple have positive
product, since otherwise the Gram determinant is at most
1−3m²−2m³ < 0. Orient the rays so all six overlaps are
positive.

Write e = 1−m and G = eI + mJ + E, with J the all-ones
matrix. Let S be the sum of the six excesses Eᵢⱼ above
the diagonal. Applying G ≤ 3I to the vector of ones gives

    S ≤ 4−6m < 5e/4.

The sum of their squares is at least e². Indeed G has
a kernel vector in dimension three, giving E a Rayleigh
quotient at most −e. Taking absolute values of its entries
gives a Rayleigh quotient at least e since E is entrywise
nonnegative. Thus trace(E²) ≥ 2e².

Write the largest excess as (1−d)e. Then 0 < d < 1/5,
since the rays are distinct and

    e² ≤ Σ Eᵢⱼ² ≤ (1−d)e S,            i < j.

In fact d < 1/20. The other excesses sum to less than
(1/4+d)e, giving

    1 ≤ (1−d)² + (1/4+d)²,

which fails throughout [1/20,1/5]. Thus one overlap is
1−de > 0.978.

This pair must be across the two bases. Otherwise put
A = p · q > 0.978, B = s · t ≥ m, exchanging bases
if necessary. Test Q at λ = 1/4 on vectors of the form
(a,a,b,b). The determinant condition requires

    (1−7A/8)(1−7B/8) ≥ m²/4,

but the left side is below 0.072 and the right side is
above 0.083.

## 3. Excluding the last case

Relabel so p · s = 1−de. This time set

    λ = sqrt((3m+1)/(12m)),        r = 3(2λ−1).

Then 0.625 < λ < 0.630 and 0.75 < r < 0.78. We use

    (1+2λ)mr = 1,           r²(1−λm) = 1−λ.

The first follows from the definition. For the second,
the cubic gives (3m+1)³ m = 27(1−m²)², hence
8λ³ = 1/m²−1. Substitution gives
1−λm = (1−λ)(1+2λ)²m² as required.

In Q first take the comparison overlaps p · s = 1 and
all other overlaps m. The vector (1,r,1,r) then lies
in its kernel by the two identities and
1−2λ²+λ = (1−λ)(1+2λ).

Now test the actual Q on that vector. A decrease of de
in p · s permits only the following increases elsewhere,

    (1−2λ²)r (E₁₂+E₃₄) + λr (E₁₄+E₂₃) + λr² E₂₄ ≤ λde.

All coefficients on the left exceed λ/5. Hence the five
remaining excesses sum to at most 5de. The sum of squares
bound now requires

    1 ≤ (1−d)² + 25d²,

impossible since 0 < d < 1/20. This proves the theorem.

## 4. Sharpness

Keep λ and r from §3, and put L = sqrt(2λ−1),
a = 1/sqrt(2+L²). Use x,y the first two coordinate axes.
Take the other slots in the directions

    u = (0,L,1),         v = (0,1,−L),
    w = (L,0,1),         z = (1,0,−L).

First allow one coincident pair,

    p = s = a (1,1,−L),
    q = (a/r) (1,L²,L),        t = (a/r) (L²,1,L).

These are unit vectors since r = 3L² and
1+L²+L⁴ = (2+L²)r². The latter follows from
(12λ²−3)² = 1+8λ³ by factoring and taking λ > 1/2.
The four required perpendicularities hold, and all overlaps
except p · s are a²/r = m. Perturb p and s independently
in their prescribed planes. This gives distinct rays with
smallest overlap arbitrarily close to m.

## 5. A second cap from minimal cardinality

Suppose the exceptional partition of 072c occurs in a
**minimum-cardinality** uncolourable real system. A triple
of forced ones of the large group cannot have perpendicular
contacts to the three slots of a single basis. Otherwise
adjoining that basis would already give an uncolourable
system using at most three new rays.

Here is the exact single-basis test. For three pairwise
nonorthogonal rays P,Q,R write A,B,C for their pairwise
absolute inner products, in the order PQ,PR,QR. The
contact basis exists precisely when

    A² + B² + C² + 2ABC ≤ 1,

equivalently when the three acute angles sum to at least π.

Indeed orient P,Q so that P · Q = A, and let ε be the
sign of (P · R)(Q · R). We need a unit vector h in R⊥
with (P · h)(Q · h) = A. This is necessary by §1, and
suffices since the projections of P,Q onto h⊥ are then
perpendicular. If one vanishes the other still permits
the two remaining slots. The product at h takes zero
somewhere in R⊥. Its maximum, from the two projected
vectors in R⊥, is

    (A−εBC + sqrt((1−B²)(1−C²)))/2.

For ε positive comparison with A gives the criterion.
For ε negative the Gram determinant already implies the
criterion and the maximum is no smaller. The angle form
follows by writing A ≤ −cos(arccos B + arccos C).

Thus every triple of forced ones has positive product of
inner products and perimeter less than π. Orient all
representatives to have positive mutual inner products.
Let c be the closest point of their convex hull to the
origin. It is nonzero and c · p ≥ |c|² for every
representative p. Write c = h cos ρ with h a unit vector.
All representatives are in the closed cap of radius ρ
about h. On its boundary at most three representatives
suffice to contain c in their convex hull, by planar
convexity in the supporting plane.

One or two such representatives give ρ < π/4 immediately.
For three of them their azimuthal gaps θᵢ about h sum to
2π and are at most π since their triangle contains c.
The spherical edge for a gap θ is

    2 arcsin(sin ρ sin(θ/2)) ≥ 2ρ θ/π.

The left side is concave on [0,π], so lies above its chord.
The perimeter is at least 4ρ and less than π, proving the
open cap assertion.
