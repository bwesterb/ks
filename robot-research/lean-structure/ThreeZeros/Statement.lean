import ThreeCentres.Main

/-!
# 000 at three independent rays: definitions (math-model 056bt, "The sharp cost of forbidding 000 at three independent rays")

Definitions only.  Theorems: `Main.lean` (READ THIS), `General.lean` (any number of terminals); the examples: `Examples.lean`.

From `ThreeCentres`: `Terminals x X Y Z`: different rays of `ℝ³`, no two at a right angle; `AllZero x T X Y Z`: some set of 1s without a right angle (all right
angles of the family count) contains none of the three and a ray of every base of the list `T`; `covered T`: the rays of the bases of `T`; `star T v`: the bases of
`T` through `v`; `extras x T D`: the pairs of covered rays off `D` at a right angle that are in no base of `T`.
Here a base of `T` may miss all three terminals, a terminal may be in no base, and `T` need not contain all bases of the family.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeCentres

namespace ThreeZeros

variable {V : Type}

/-- **The values `p`, `q`, `r` at `X`, `Y`, `Z` are possible**: a set of 1s without a right angle that meets every base of `T` and contains exactly those of the
terminals whose value is `true`. -/
def Possible (x : V → E) (T : Finset (Finset V)) (X Y Z : V) (p q r : Bool) : Prop :=
  ∃ c : Set V, NoRightAngle x c ∧ (X ∈ c ↔ p = true) ∧ (Y ∈ c ↔ q = true) ∧ (Z ∈ c ↔ r = true) ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c

/-- All rays of `D` can be 0 at the same time. -/
def ZeroOn (x : V → E) (T : Finset (Finset V)) (D : Set V) : Prop :=
  ∃ c : Set V, NoRightAngle x c ∧ (∀ d ∈ D, d ∉ c) ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c

end ThreeZeros
