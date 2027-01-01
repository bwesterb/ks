# A multiplicative identity at reflected endpoints

Use the real coplanar leaves of
[101n](101n-a-unique-hexagon.md), the same unit normal e,
and the same quartic P. This note gives a hand identity for
the level test on a pair. It strengthens the contact bound
of [101p](101p-swapping-a-leaf.md) to an **exact equality**.

Let Mᵢ = e × dᵢ with unit leaves, signed so their three
mutual dot products have the common sign of σ. Define
nonzero scalars αᵢ by

    Mᵢ·Mⱼ = −αᵢ αⱼ        for distinct indices i,j.

For negative σ the αᵢ can all be positive reals. For positive
σ take them positive imaginary, using complex arithmetic only
to encode phases. Indeed take |αᵢ|² = |pᵢⱼpᵢₖ/pⱼₖ| where
pᵢⱼ = Mᵢ·Mⱼ. Define

    Hᵢ⁺ = Mᵢ + αᵢ e,         Hᵢ⁻ = Mᵢ − αᵢ e,
    Zᵢ(u) = (Hᵢ⁻·u)/(Hᵢ⁺·u).

A dot product with a complex vector here is bilinear.
In the real case the two H triples are the completely
blocked bases, up to normalisation.

## 1. The identity

Take a basis on a blocker B = Mⱼ + s e, s real, with the
two remaining unit rays u,v both available and nonhorizontal.
At each index i other than j the basis is level exactly when

    (αⱼ−s)² (Hᵢ⁻·u)(Hᵢ⁻·v) = (αⱼ+s)² (Hᵢ⁺·u)(Hᵢ⁺·v).             (1)

Consequently at a level pair, where the quotients are
defined,

    Zⱼ(u) = Zⱼ(v) = (s+αⱼ)/(s−αⱼ),
    Zᵢ(u) Zᵢ(v) = Zⱼ(u)²            for all three indices i.       (2)

The cases s = ±αⱼ cannot occur for a level pair. They are
real only with negative σ, and the respective Hⱼ is already
in two level bases, its completely blocked basis and the
basis with its leaf. This uses the pencil bound of 101n.

**Proof.** Write π for projection to the plane of u,v and
k for the remaining label. The level test of 101n is

    (dᵢ·u)(dₖ·u) = (dᵢ·v)(dₖ·v).                               (3)

Indeed the factors (e·u)(dⱼ·u), (e·v)(dⱼ·v) are opposite.
To see the factorisation of (1) set

    x = (αⱼ−s) Hᵢ⁻,          y = (αⱼ+s) Hᵢ⁺.

Then

    π(x+y) = 2π(αⱼ Mᵢ − αᵢ Mⱼ),
    π(x−y) = −2(s Mᵢ + αᵢ αⱼ e).

The first formula uses πMⱼ = −s πe. The second vector is
already perpendicular to B. The vector αⱼ Mᵢ − αᵢ Mⱼ
before projection is horizontal and perpendicular to Mₖ,
hence proportional to dₖ. The second is perpendicular to dᵢ.
Neither projected leaf can vanish since B is no leaf.
Thus in u,v coordinates the two projected vectors
are proportional, respectively, to

    (dₖ·u, dₖ·v),        (−dᵢ·v, dᵢ·u).

Now twice the difference of (x·u)(x·v) and (y·u)(y·v) equals

    ((x+y)·u)((x−y)·v) + ((x+y)·v)((x−y)·u).

It vanishes exactly under (3). This proves (1).

For positive σ the three Z values have modulus one. Along a
pair of label j the three phases are reflected in the phase
of Zⱼ. On the hexagon of 101n, if the next three edges have
labels i,j,k then the starting vertex u satisfies

    Zⱼ(u) = ± Zᵢ(u) Zₖ(u).

To see this apply (2) three times. The resulting triple is
the componentwise reciprocal of the original multiplied by
(ZᵢZₖ/Zⱼ)². Reflection across the horizontal plane after
three steps gives exactly the reciprocal.

## 2. Exactly when a blocked basis touches a pair

Suppose σ < 0 and {u,v} is a level pair of label j as
above. For either i ≠ j, some endpoint is perpendicular
to Hᵢ⁺ or Hᵢ⁻ **if and only if**

    1+s² = αᵢ² (1+αⱼ²).                                        (4)

In that case one endpoint is perpendicular to Hᵢ⁺ and the
other to Hᵢ⁻. This works even if the second blocked basis
is absent from the family.

Indeed (1) forces a zero of one product to give a zero of
the other. No endpoint can be perpendicular to both Hᵢ⁺,Hᵢ⁻
since the endpoint is nonhorizontal. This forces their two
projections into the u,v plane to be perpendicular. Taking
the dot product gives

    (1−αᵢ²)(1+s²) = αᵢ²(αⱼ²−s²),

which is (4). Conversely, with perpendicular projections
the products of the u and v coordinates of those two
vectors either have opposite signs or both vanish. The
projections are nonzero since Mᵢ and Mⱼ are distinct rays.
Equation (1) therefore forces both products to vanish.

In the notation of 101p put Aᵢ = aᵢ². Use mᵢ = hᵢ−aᵢe,
choosing signs so Mᵢ = mᵢ/√(1−Aᵢ). Then
αᵢ = aᵢ/√(1−Aᵢ), and (4) for a
blocker written mⱼ + t e, with t = s√(1−Aⱼ), becomes

    1−Aⱼ+t² = Aᵢ/(1−Aᵢ),         t² = Aᵢ²/(1−Aᵢ) − Aₖ.          (5)

This recovers the discriminant of 101p directly. Further,

* Aᵢ = 1/2 is impossible for a contact since it would give
  t² = Aⱼ and make the blocker itself one of the H rays.
* If the blocker is the mate of Hⱼ⁺ or Hⱼ⁻ in a basis at
  dⱼ, then t = ∓(1−Aⱼ)/aⱼ. The left side of the first
  equality in (5) becomes (1−Aⱼ)/Aⱼ > Aᵢ/(1−Aᵢ).
  Thus **neither completely blocked basis can touch
  either endpoint**. For label j itself this also uses
  uniqueness of the common perpendicular of the endpoint
  and dⱼ.
* Each contact requires Aᵢ > Aₖ. Indeed Aᵢ ≤ Aₖ would
  give Aᵢ < 1/2 and Aᵢ²/(1−Aᵢ) < Aₖ. Thus among all
  pairs of one label j there can be contacts with the
  blocked bases at only one other label i. At most two
  blockers of label j can supply them, by (5).
