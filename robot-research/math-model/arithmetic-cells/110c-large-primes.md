# At a single prime from eleven upwards the whole graph retracts

Let G be the 37 real rays with primitive squared lengths in
D = {1,2,3,5,6}. Fix **one prime p ≥ 11**. Enlarge G to all
primitive integer rays of squared lengths

    d · p^(2a),       d ∈ D,       a ≥ 0.

**Theorem.** There is a map of this infinite family onto G which
fixes G pointwise and takes perpendicular pairs and bases to
perpendicular pairs and bases. Consequently every uncolourable
finite family in it has **at least 31 rays**. At 31 it is congruent
to [Conway–Kochen](../../experiments/local-minimality/ck31.txt)
and lies in one cell.

The retraction, including the small determinant calculation below,
is a hand argument. The order and equality consequence uses the
finite checks on G. For the other small primes see the distinct
arguments at [five](110-five-adic-cells.md) and
[three](110b-powers-of-three.md). At two the primitive squared
length never has order greater than one.

## 1. Neighbours for an arbitrary odd prime

Here take p ≥ 7. A cell consists of the G rays expressed in an
orthonormal lattice L, initially ℤ³. For an isotropic line ℓ
modulo p, lift its generator to u in L with u·u divisible by p².
Starting with any lift, adding p times a lattice vector changes
the norm squared divided by p modulo p by an arbitrary amount,
since twice the dot product with u is a nonzero functional.
Take the neighbouring lattice

    L₀ = {x ∈ L : x·u ≡ 0 mod p},
    L′ = L₀ + ℤ (u/p).

The definition is independent of the lift. Indeed u′ = bu + pz
with b prime to p and both lengths squared divisible by p² gives
u·z ≡ 0 mod p. L and L′ meet in L₀ with index p on both sides.
L′ is integral of covolume one.

For completeness such a lattice in dimensions two or three has
an orthonormal basis. The open ball of radius 1/√2 has volume
greater than one in either dimension. Project into a fundamental
domain of volume one by lattice translations. Two points of the
ball differ by a nonzero lattice vector, of squared length less
than two and therefore one. Split off that vector orthogonally,
possible over the integers by integrality. Continue in the
complement, still of covolume one.

The step can be reversed by the same construction. For y ∈ L
outside L₀, py ∈ L′ is primitive modulo p there. Its isotropic
line in L′ gives L₀ as the kernel of the new functional and
adjoining y recovers L. Thus each cell has one labelled back
step and we can use the tree of nonbacktracking walks.

Here is the level argument in these coordinates. If a primitive
x in L has level a > 0 and reduces to ℓ, then x/p is in L′
by the lift calculation. It is primitive, since pL′ ⊆ L and any
further divisor would divide x in L. The level falls by one.
For any other isotropic line x does not belong to L₀, because
distinct isotropic lines in a nonsingular ternary space cannot
be perpendicular. Then px is primitive in L′ and the level rises
by one. Indeed p does not divide px there, and a different prime
dividing it would divide p²x in L. At level zero the common rays
are exactly the x with x·u ≡ 0 mod p, and they stay primitive
since their squared lengths are squarefree.

It follows as in 110 §1 that each ray occurs in a connected
subtree, every pair and basis occurs in a cell, and every finite
family admits a finite supporting tree with the same properties.
All cells stay in the specified arithmetic class by the same
level change in reverse.

## 2. A determinant forces a half-turn

Let x,y be distinct rays of the overlap H at a step from G.
Their reductions cannot be proportional. Otherwise p² divides

    Δ = |x × y|² = (x·x)(y·y) − (x·y)²,       0 < Δ ≤ 36.

Their cross product therefore generates the isotropic line ℓ,
so p divides Δ. The same calculation shows H is independent.

For p ≥ 11 the only possibilities are **Δ = p = 11 or 29**.
Here is the whole calculation. Only products of squared lengths
at least eleven matter. Take the entries from signed permutations
of the five representatives of G.

| Squared lengths | Possible absolute dot products | Δ with a prime divisor ≥ 11 |
|---|---|---|
| 2,6 | 0,1,2,3 | 11 |
| 3,5 | 1,3 | none |
| 3,6 | 0,2,4 | none |
| 5,5 | 0,1,2,3,4 | none |
| 5,6 | 0,1,3,4,5 | 29 |
| 6,6 | 1,2,3,4,5 | 11 |

Put w = x × y. The half-turn around w,

    Rz = 2(z·w)w/p − z,

takes L onto L′. It preserves L₀. If z ∈ L is outside L₀,
pRz reduces to a generator of ℓ and has squared length divisible
by p². Thus Rz ∈ L′ by the lift calculation, and the covolumes
agree. Every h in the overlap has h·w divisible by p and

    |h·w| ≤ √(6p) < p.

Hence R fixes the entire overlap as rays.

If H contains at most one ray, there is still an orthogonal
identification of the two cells fixing H. Any common ray has the
same primitive squared length on both sides, and each length in
G is one orbit under signed permutations.

Start with the identity in the initial cell and extend outward
with these identifications. Since the cells of each ray are
connected this gives a well-defined map. It preserves pairs and
bases because each lies in a cell. In particular every colouring
of the image pulls back.

## 3. Sharpness

The one-cell check in [110 §5](110-five-adic-cells.md) gives the
bound. If there are 31 rays, the map is injective on the family
and its image is one of the six CK copies. Every basis of that
copy is necessary even with all pairs, so every basis in the
image comes from an original basis. Otherwise colour after
omitting the missing basis and pull back.

Take a shortest supporting tree, retracting into one of its
cells, and suppose an edge separates two nonempty exclusive parts.
In the image delete the overlap H. Both sides still have rays.
Indeed a side with every image in H would have no edge incident
to any of its exclusive rays since H is independent. Join two
remaining CK rays if they share a CK basis, including a basis
with its third ray in H. No component crosses the cut. In each
part every ray needs degree at least three and a basis using
only that part and H, since the original family is ray-critical.

[larger.py](larger.py) checks this tiny partition problem. Run
`python3 -B larger.py`. Use a fixed CK copy and all possible H,
a list invariant under signed permutations. The multi-ray H
are computed by taking a cross product as above and testing
every G ray for orthogonality to it mod p.

| Overlap | Component sizes outside H | Number |
|---|---|---:|
| empty or singleton | 31 | 7 |
| empty or singleton | 30 | 28 |
| singleton | 28 + 2 | 1 |
| singleton | 26 + 2 + 2 | 2 |
| three rays at 11 | 28 or 29 | 4 or 8 |
| two rays at 29 | 29 or 30 | 12 or 12 |

No nontrivial partition meets the degree and basis conditions.
Thus the shortest tree has one cell. The checker also records
the eight seven-ray overlaps at seven for separate use.
