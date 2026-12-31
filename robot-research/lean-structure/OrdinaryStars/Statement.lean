import ThreeStars.Statement

/-!
# Three threefold stars and one twofold star (math-model 056s): the statement

Only the statement.  From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors on different lines without a colouring;
`orthGraph x`: the graph of ALL right angles; `TwoThreefold.Twelve x`: `IsKS x`, every ray needed (without the ray and the bases
through it there is a colouring), at most thirty rays, exactly twelve bases, all geometric bases counted; `EndPrices.numBases G v`: the
number of bases (triangles) through `v`.

The only numerical hypothesis is `ThreeStars.CentreTable`, the two rows of `threefold.cpp` that belong to 056q; 056s needs no other.
-/

open Classical TriangleRules

namespace OrdinaryStars

/-- **The theorem of 056s**: a ray-critical uncolourable family of exactly 29 rays with exactly twelve bases has at most two rays in
three bases.  (No ray is in more than three: `TwoThreefold.Twelve.le_three`.) -/
def AtMostTwo29 : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), TwoThreefold.Twelve x → Fintype.card V = 29 →
    (Finset.univ.filter fun v => EndPrices.numBases (orthGraph x) v = 3).card ≤ 2

/-- The same with 056q: 29 or 30 rays. -/
def AtMostTwoBoth : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), TwoThreefold.Twelve x → 29 ≤ Fintype.card V →
    (Finset.univ.filter fun v => EndPrices.numBases (orthGraph x) v = 3).card ≤ 2

end OrdinaryStars
