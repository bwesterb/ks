# A single row determines the field up to square roots

Let X be a ray-critical finite real KS system in three dimensions.
Use its full perpendicularity graph G and unit representatives. For
**any** ray v define

    c(x,y) = (x·y)²,     gₓ = c(v,x),
    Rᵥ = ℚ(gₓ for all x),          F = ℚ(c(x,y) for all x,y).

For a second, purely planar measurement project every ray other
than v orthogonally to the plane perpendicular to v. Denote the
resulting directions by pₓ, allowing repeats. Put

    Pᵥ = ℚ(c(pₓ,pᵧ) for x,y ≠ v).

Write H for the horizontal rays in X, those perpendicular to v.
The remaining rays other than v are **active**. Let k be the
number of connected components on active rays.

**Theorems.**

* If **G−v is connected**, F/Rᵥ is multiquadratic. This applies
  at every v in a minimum system by the rotation argument of
  [round 16](../../notebook/16-minimal-systems.md), or even in a
  ray-critical system through 41 by [051](../connectivity/051-cuts-and-types.md).
  In particular if F has finite odd degree over ℚ, **every row
  generates F** under this connectivity hypothesis.
* Always Rᵥ ⊆ Pᵥ ⊆ F, and F/Pᵥ is multiquadratic of degree
  at most 2^(k−1). Thus if **G−N[v] is connected**, the angles
  in this one plane give **the entire field**. Through 31 rays
  the degree is at most four by
  [051b](../connectivity/051b-twenty-three-on-one-side.md).
* There is an **exact formula** for both extensions below. Having
  a single rational row need not give F = ℚ. In Peres 33 exactly
  three of the rows are rational and their missing square root
  is √2.

The field assertions refer to a fixed placement. The signs in a
reconstruction may depend on the placement. Squaring the cosines
discards orientation information.

## 1. Propagating along the edges

Use v as vertical axis and orient x ≠ v as (zₓ,√gₓ) with zₓ
a plane vector. On an edge xy with neither endpoint v,

    zₓ·zᵧ = −√(gₓgᵧ),       det(zₓ,zᵧ)² = 1−gₓ−gᵧ.

Let J be the positive quarter-turn. Then

    zᵧ = (−√(gₓgᵧ) zₓ ± √(1−gₓ−gᵧ) Jzₓ)/(1−gₓ).

Choose the first zₓ on the first coordinate axis with length
√(1−gₓ). Propagate along a spanning tree of G−v. This works
also for horizontal endpoints and for zero determinants. The
calculation adjoins only square roots of elements of Rᵥ, so F
is inside an elementary abelian 2-extension of Rᵥ. Any intermediate
extension is again Galois with elementary abelian 2-group.

For a number field F this puts **the entire odd part of [F:ℚ]**
in the degree of every row. If F contains transcendental elements,
each row has the same transcendence degree as F. If even one
row is rational, then F is a totally real multiquadratic number
field. By [049d](049d-real-embeddings-and-one-generator.md)
a graph with a rational row and unique labelled placement,
under the connectivity hypothesis, therefore admits integer
homogeneous coordinates after rotation.

## 2. Exactly which radicals are needed?

We give the precise extension for connected G−v. Every horizontal
ray has an active neighbour, since besides v it can have at most
one horizontal neighbour and the minimum degree is three. Each
active component has a triangle by the elementary restoration
argument of 051b §1.

Use representatives v+uₓ for active rays, with uₓ horizontal.
Define

    Lₓ = |uₓ|² = (1−gₓ)/gₓ,
    Bₓᵧ = uₓ·uᵧ,
    Dₓᵧ = det(uₓ,uᵧ),      dₓᵧ = Dₓᵧ² = LₓLᵧ−Bₓᵧ².

Every Bₓᵧ belongs to F. Indeed 1+Bₓᵧ is
tr(Qᵥ Qₓ Qᵧ)/(gₓgᵧ), where Q denotes the rank-one projector.
These traces belong to F by [049b](049b-the-field-of-squared-cosines.md).

Choose all edges on active rays, then join the k components by
k−1 additional links. A link is a path through one horizontal
ray, or two consecutive horizontal rays. This suffices because
G−v is connected and G[H] is a matching with possible isolates.
The following table concerns the active endpoints x,y.

| Step | Bₓᵧ | dₓᵧ |
|---|---:|---:|
| Ordinary edge | −1 | (1−gₓ−gᵧ)/(gₓgᵧ) |
| Link via one horizontal ray | ±√(LₓLᵧ) | 0 |
| Link via two horizontal rays | 0 | LₓLᵧ |

Indeed in the second row the projections are parallel and in
the third row they are perpendicular. Fix a step f with d_f > 0.
Such a step exists even in one active triangle, since an orthogonal
triple of active rays cannot lie in one plane through v. Then

    F = Rᵥ( √(LₓLᵧ) for the one-horizontal links,
            √(d_e d_f) for every step e with d_e > 0 ).            (1)

For inclusion in F note that DₓᵧD_ab = BₓₐBᵧb−BₓbBᵧₐ.
For the converse identify the projection plane with ℂ. The ratio
uᵧ/uₓ is (Bₓᵧ+iDₓᵧ)/Lₓ. Take a product along any walk. Its
real part uses only even products of D's, which lie in the field
on the right of (1) by pairing and dividing by d_f. Thus we know
Bₓᵧ for **all** active pairs, and recover

    c(x,y) = gₓgᵧ (1+Bₓᵧ)².

For horizontal h choose an active neighbour a. Then h is the
direction Juₐ. This gives c(h,x) = gₓ(Lₓ−Bₐₓ²/Lₐ) on active
rays, and c(h,h′) = Bₐb²/(LₐL_b) for two such neighbours a,b.

The degree is 2 to the rank of the displayed radicands in the
square-class group of Rᵥ. To see the rank assertion directly,
adjoin square roots of independent classes successively. At each
stage the products of previously adjoined roots form a basis,
each a different sign character. An element whose square is in
the ground field is a simultaneous eigenvector for all sign
changes, hence a scalar times one basis product. So the next
independent class doubles the degree.

For k = 1 the whole obstruction to Rᵥ = F is therefore **different
square classes on active edges with positive slack**. They are
the labels of [018](../outside-literature/018-geodetic-splitting.md),
which gives additional cycle restrictions. Edges where the slack
vanishes are harmless in (1).

## 3. Forget all the heights instead

Now take only the squared cosines between the planar projections.
We already have Pᵥ ⊆ F by Bₓᵧ²/(LₓLᵧ) for two active rays and
the horizontal formulas above. These inclusions use no links.

Choose orthonormal planar axes along two perpendicular members
of H, which exist since v is in a base. A third horizontal ray
has finite nonzero slope t₀. A projected direction of finite
slope t gives t² in Pᵥ by its squared cosine with the first
axis. Its squared cosine with the third ray gives

    2tt₀ = c(pₜ,pₜ₀)(1+t²)(1+t₀²) − 1 − t²t₀².

Thus planar representatives wₓ = (1,t) or (0,t₀) can be chosen
whose **mutual inner products** all belong to Pᵥ.

Write each active ray as wₓ+hₓv. For every active edge

    hₓ hᵧ = −wₓ·wᵧ ≠ 0.                                          (2)

An odd cycle suffices to obtain one squared height by alternating
products. In particular at a triangle xyz divide the product
for xy and xz by the product for yz. Starting with hₓ² and
following edges gives all squared heights and all pair products
in the component. Thus gₓ = hₓ²/(|wₓ|²+hₓ²) belongs to Pᵥ.
This proves Rᵥ ⊆ Pᵥ.

Choose one squared height qⱼ from each component. Then

    F = Pᵥ( √(q₁qⱼ) for 2 ≤ j ≤ k ).                               (3)

The right side gives all cross-component products by (2),
hence all of F. Conversely choose x in the first component and
y in component j with wₓ·wᵧ ≠ 0. Such a choice exists since
the projections of a triangle span the plane. Expanding

    c(x,y)(|wₓ|²+hₓ²)(|wᵧ|²+hᵧ²) = (wₓ·wᵧ+hₓhᵧ)²

recovers hₓhᵧ in F. Ratios within the components recover the
specified product of heights. This proves (3).

In particular, once the projected directions themselves are
fixed, the only choices in a placement are sign flips of the
heights on whole components. Simultaneous reversal is a global
reflection. This is a geometric reason to distinguish deletion
of v from deletion of its entire closed neighbourhood.

## 4. Controls

Run `python3 -B rows.py`. The [checker](rows.py) computes in
ℚ(√2), confirms active connectivity at every ray, and tests
the square classes in (1) on every rational row.

| System | Rᵥ = ℚ | Rᵥ = ℚ(√2) | F |
|---|---:|---:|---|
| Conway–Kochen 31 | 31 | 0 | ℚ |
| Peres 33 | 3 | 30 | ℚ(√2) |

In each of the three exceptional Peres rows at least one product
d_e d_f is twice a rational square. All others there are squares
or twice squares. Thus adjoining the square root really is
necessary even with active connectivity.
