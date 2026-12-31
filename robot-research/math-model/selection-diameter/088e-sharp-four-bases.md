# The exact cap threshold for four real bases

For a real unit pole h in dimension three write c(v) = (h·v)²
using unit representatives. Let D = 0.149033070856… be the
constant defined in [088d §2](088d-two-uses-of-a-ray.md).

**Theorem, hand proof.** Given any four real orthogonal bases
there exists an independent set meeting them all with c ≥ D
on every selected ray. The constant is best possible.

Consequently any independent selection inside an open cap of
radius asin √D can be extended if it misses at most four
required bases. In particular every such cap in a KS system
misses at least five bases. To see the first assertion apply
the theorem to the remaining bases. A ray of height at least
D is compatible with every ray of height above 1−D.

This sharpens the four-basis result 0.149 in
[027e](../zero-arcs/027e-propagating-margins.md), and identifies
the obstruction causing that threshold. The proof uses the
four-basis hand lemma and one inequality of 027e. There is
one positive definite matrix of size five to check in §3.

## 1. Four choices of row

Suppose no selection exists. Call a slot low if c < D and
make low slots unavailable. Select any forced ray of an unmet
basis with only one available slot. Remove every basis it
meets and forbid every ray perpendicular to it. Repeat.
There must be a fully blocked basis at some point by the
hand lemma in 027e §1.

Use units of D. A low slot has cost 1, indicating an upper
bound on its height divided by D. A slot ruled out by a
selection x has cost (1−c(x))/D, which is at most the sum
of the costs of the two slots forcing x. A positive cause x
appears at most once in any row, since a basis with two
slots perpendicular to x would already have been met.

The first two forced selections x,y have costs at most 2,3.
A basis blocked at or before this stage would have total
cost at most 2+3+1 = 6, impossible as 6D < 1. Hence there
must be three forced selections x,y,z, followed by a blocked
basis. One slot of this basis must be blocked by z, again
since 6D < 1. This gives two perpendicular choices, z and
that slot, with the other two slots at each blocked by
causes from

    00,       x0,       y0,       xy,

where 0 means low. We can interchange the two rows.
Their four slots have total height at least one, since the
two perpendicular choices have total height at most one.
Thus their total cost is greater than 6. The causes of y
were either 00 or x0. We call these cases separate and
linked.

## 2. Reductions

**Both rows xy.** Both blockers are used on both sides.
By [049zl](../fields/049zl-repeated-supports.md),
|x·y| ≤ 1/3. In the separate case their squared heights
are at least 1−2D, giving overlap at least 1−4D > 1/3.
In the linked case, project h onto the plane perpendicular
to the low slot at y and take the resulting ray p.
Its squared height exceeds 1−D. Since x and p block
the other two slots at y,

    |x·y| ≥ |(x·y)(y·p)| = |x·p|
           ≥ √((1−2D)(1−D)) − √2 D > 1/3.

**Separate case left over.** The only pairs with total cost
above 6 are xy with x0 or y0. Use x0 by symmetry. Apply
[088b (1)](088b-sharp-three-bases.md) with common blocker
x. The variables there have P ≤ 2D and Q ≤ 3D. Hence

    1 ≤ D [2 + (√(3(1−t)) + √(2t(1−2t)))²]
      ≤ D (6+4t−16t²) ≤ 25D/4 < 1,

by Cauchy with weights 3/4 and 1/4.

**Linked case.** The row costs are now at most 2,3,4,5
in the order displayed in §1. The remaining possibilities
are as follows.

* **00 and xy.** The linked causes x,y together cost at
  most (2√7+1)²/9 by the hand estimate H(2,1) of 027e §2.
  Adding 2 still gives less than 1/D.
* **y0 and y0.** Use 088b (1) with common blocker y.
  Now P ≤ 3D and Q ≤ 2D. Cauchy with weights 2/3 and
  1/3 gives 1 ≤ D(6+6t−18t²) ≤ 13D/2 < 1.
* **x0 and y0.** The y basis and the x0 row are the first
  two bases of 088d, with x the common blocker. The y0
  row is the final basis there, its low slot playing w.
  Thus both vᵢ and w are low, and 1−c(x) < 2D.
  This contradicts the main bound of 088d.
* **x0 and xy.** The same application of 088d now has
  x ⟂ w. Its variant gives 2/13 ≤ D, impossible.
* **y0 and xy.** This is the chain in §3.

## 3. A chain followed by three contacts

Here y is forced by x and a low slot, z by y and a low
slot, and x,y,z block a basis. For every named slot take
the orthogonal projection of h onto it. Write A for the
projection of h to x⊥. Use a,b for the projections onto
the slots forcing y, and c,d for those forcing z, taking
the low slot second in each case. Use U,V,W for the three
projections in the last basis, in order of blockers x,y,z.
Then h = U+V+W with mutually perpendicular summands.

For vectors write a² for a·a. The identities needed are

    a² = a·A = a·h,        c² = c·(a+b) = c·h,
    a·b = c·d = 0,
    U² = U·A,       V² = V·(a+b),       W² = W·(c+d).

For example a+b is the projection to y⊥. We claim

    8 h² ≤ 14 A² + 12 b² + 12 d².                              (1)

Here are small integer checks. On (A,a,b,c,d,U,V,W)
form the quadratic expression with symmetric block matrix

    [ T   B ]        T = [14  −9   0   0   0]      B = [−8   0   0]
    [ Bᵀ  C ]            [−9  14   7  −7   0]          [ 2  −4   2]
                         [ 0   7  12  −7   0]          [ 0  −6   0]
    C = diag(8,4,6)      [ 0  −7  −7   8   3]          [ 3   3  −4]
                         [ 0   0   0   3  12]          [ 0   0  −7].

By the identities this is the right side of (1) minus
its left side. T has positive leading determinants
14,115,694,1289,9222. Completing squares leaves the
matrix C−BᵀT⁻¹B on U,V,W. Its off-diagonal entries make
zero contribution and its diagonal is

    (4488,2604,2899)/9222.

This proves (1), contradicting 8 ≤ (28+12+12)D = 52D.

## 4. Sharpness

Take the equality example of 088d and add a basis containing
x. Choose its two other rays by bisecting the projection of
h onto x⊥, so both have height (1−c(x))/2 = D. Requiring
height strictly above D forces x, then forces both yᵢ,
and leaves no choice in the last basis.

For a prescribed selection example, project h to the
perpendicular plane of each of these two slots and of
v₁,v₂,w from 088d. The five resulting rays have height
1−D and are pairwise nonorthogonal. They block all five
indicated slots, so they cannot be extended to the four
bases. Thus a closed cap of the same radius would fail
for arbitrary partial selections.
