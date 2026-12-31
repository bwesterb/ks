# Six remaining bases with three interior triples

The equality case of [056](056-six-after-deleting-a-basis.md)
is more varied than the central frame of Peres 33. Here is a
**39-ray real KS system rigid over ℚ(∛2)**. Removing its three
axes leaves three interior triples and three side bases. There
are 16 bases in total and 39 orthogonal pairs outside bases.

The KS contradiction and rigidity proofs are by hand.
[The exact check](cubic.py) additionally verifies that every
one of the 39 rays is necessary, every one of the 16 requirements
to hit a basis is necessary, and **every one of the 39 extra
pairs is necessary**. The second test keeps all pairwise
exclusions even at the dropped basis.

This example arose during a search for the smallest order
realizing this equality pattern. No minimal-order or novelty
claim is made. Its field differs from the cubic field of
discriminant −23 in the [constructive notes](../../writeup/constructive.md).
The polynomial X³−2 has discriminant −108, so the field
discriminant has square class −3.

## 1. Thirteen seeds

Write t = ∛2 and let S(x,y,z) = (z,x,y). For each of the
following rays V include Vᵢ = Sⁱ V, with indices modulo 3.

| V | Vector | V | Vector |
|---|---|---|---|
| e | (1,0,0) | s | (0,1,1) |
| A | (t²,t,1) | p | (0,1,−t) |
| B | (−t²,1,t) | P | (0,t,1) |
| C | (−t²,t²,t−1) | q | (0,t²,−1) |
| D | (−1,t,1) | Q | (0,1,t²) |
| E | (−1,1,t²) | r | (0,t−1,−t²) |
| | | R | (0,t²,t−1) |

The axes e₀,e₁,e₂ form a basis. For every i the other bases are

    eᵢ pᵢ Pᵢ       eᵢ qᵢ Qᵢ       eᵢ rᵢ Rᵢ
    Aᵢ Bᵢ Cᵢ₊₁     Dᵢ Eᵢ₋₁ sᵢ₊₁.

Also eᵢ is perpendicular to sᵢ. The full list of contacts from
interiors to plane rays is below, including those in a basis.
A letter in a column carries the index of the column.

| Interior | Plane i | Plane i+1 | Plane i+2 |
|---|:---:|:---:|:---:|
| Aᵢ | p | q | p |
| Bᵢ | | P | Q |
| Cᵢ | r | R | s |
| Dᵢ | p | s | P |
| Eᵢ | q | Q | s |

All these perpendicularities follow by dot products and t³ = 2.
In particular the plane rays are distinct. Within one plane the
slopes of its projected interior lines are

    t, −1/t, 1/t², −t², t²/(t−1), −(t−1)/t², −1.

The checker confirms the listed incidences are exact.

## 2. Contradiction by two cases

By cyclic symmetry take e₀ at one. Then p₀,P₀,q₀,Q₀,r₀,R₀,s₀
are zero. In each other plane the upper-case partner is the
complement of its lower-case partner.

The base D₂ E₁ s₀ forces one of the following.

1. D₂ is selected, so p₂ = 0 and p₁ = 1.
2. E₁ is selected, so q₁ = 0 and q₂ = 1.

**First case.** A₁ and B₁ are both zero, so C₂ is one.
Hence r₂ = s₁ = 0. In D₀ E₂ s₁ the first member is blocked by
P₂, so E₂ is one and q₂ is zero. Now B₀ and C₁ are blocked
by Q₂ and R₂ respectively. Thus A₀ is selected, giving q₁ = 0.
In D₁ E₀ s₂ the first two members are blocked by p₁ and Q₁,
so s₂ is selected. This empties A₂ B₂ C₀, whose members are
blocked by p₁, Q₁, s₂ respectively.

**Second case.** If p₂ = 0, the base D₀ E₂ s₁ forces s₁ to one
because P₂ and q₂ block the first two members. But then
A₁ B₁ C₂ is blocked by q₂, P₂, s₁. So p₂ = 1. Now p₂ and Q₁
block A₂ and B₂, forcing C₀ to one. Hence r₁ = 1 and s₂ = 0.
In D₁ E₀ s₂ the ray E₀ is blocked by Q₁, so D₁ is one,
giving p₁ = 0. This empties A₀ B₀ C₁, blocked by p₂, P₁, r₁.

## 3. Rigidity without assuming any cyclic symmetry

Take **any** realization of the indicated perpendicularities
by distinct real rays. Use the e basis as our coordinate axes.
The seven other neighbours in each coordinate plane have two
nonzero coordinates. Each interior has known plane contacts in
at least two different planes. Such a contact in plane i forces
both coordinates i+1,i+2 nonzero, since otherwise the interior
would coincide with eᵢ. Thus all three coordinates of each
interior are nonzero.

For an interior x the three ratios

    Lᵢ(x) = xᵢ₊₁ / xᵢ₊₂

multiply to one. A contact with pᵢ fixes Lᵢ(x) to a value αᵢ
depending only on pᵢ. A contact with Pᵢ fixes it to −1/αᵢ.
Define βᵢ,γᵢ,δᵢ similarly for qᵢ,rᵢ,sᵢ.

Apply the product rule to Aᵢ, Dᵢ and Eᵢ, using the contact table.

    αᵢ βᵢ₊₁ αᵢ₊₂ = 1,
    αᵢ δᵢ₊₁ (−1/αᵢ₊₂) = 1,
    βᵢ (−1/βᵢ₊₁) δᵢ₊₂ = 1.

Writing V = α₀α₁α₂ gives βᵢ = αᵢ/V, and

    δᵢ = −αᵢ₊₁/αᵢ₋₁ = −βᵢ₋₁/βᵢ₊₁ = −αᵢ₋₁/αᵢ₊₁.

Hence all |αᵢ| are equal. Reflecting a coordinate changes the
signs of the other two α values. We may therefore make all three
equal to one common signed value a. Then βᵢ = 1/a² and δᵢ = −1.
The product rule for Cᵢ gives γᵢ = γᵢ₊₁, say γᵢ = b.

At least two known ratios determine every interior, including
Bᵢ. The contact table now forces the interiors to be cyclic
rotates of

    A = (a²,a,1),     B = (−a²,1,a),     C = (−b,b,1),
    D = (−1,a,1),     E = (−1,1,a²).

So D₀ ⟂ E₂ gives a³ = 2, and A₀ ⟂ C₁ gives a²−ab+b = 0.
This forces a = t and b = t²/(t−1). All plane rays are fixed by
their corresponding ratios. Thus even allowing additional
perpendicularities, the realization is unique up to an orthogonal
transformation and rescaling representatives.

All squared cosines belong to ℚ(t). The squared cosine between
p₀ and e₁ is 1/(1+t²), which recovers t² and hence t = 2/t².
The intrinsic squared-cosine field is therefore exactly ℚ(t).

## 4. Checking criticality

Run with assertions enabled.

    python3 -B cubic.py

The checker represents a + bt + ct² by the three integers a,b,c,
using t³ = 2 and irreducibility over the rationals. For each
deletion it looks for an independent selection hitting all
remaining bases. On deleting just the axes it computes the type
of [056b](056b-deleted-basis-types.md). All 24 blocked states
on D,O,Z occur, as in the central deletions of Peres 33 and
Conway–Kochen 31. Here the three planes each have three pairs
and one additional contact.
