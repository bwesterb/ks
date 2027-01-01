import MissedAngles.Systems
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Two stars and two further bases: definitions (math-model 091j)

Only definitions.  `E` is Euclidean 3-space, `X` a unit vector.
-/

open scoped InnerProductSpace
open TriangleRules

namespace StarsAndBases

/-- **Pair contexts**: for each index `j` the two leaves `L j false`, `L j true` of a base with one slot at a right angle to `X`.  They are unit
vectors at a right angle, both active (not at a right angle to `X`), and their plane contains `X`.  Repetitions are allowed. -/
structure Contexts {J : Type} (X : E) (L : J → Bool → E) : Prop where
  unit : ∀ j b, ‖L j b‖ = 1
  orth : ∀ j b, ⟪L j b, L j (!b)⟫_ℝ = 0
  plane : ∀ j b, X = ⟪X, L j b⟫_ℝ • L j b + ⟪X, L j (!b)⟫_ℝ • L j (!b)
  active : ∀ j b, ⟪X, L j b⟫_ℝ ≠ 0

/-- **The closure of a set `Q` of prescribed rays**: a leaf is forced if its partner is at a right angle to a prescribed or forced ray. -/
inductive Forced {J : Type} (L : J → Bool → E) (Q : Set E) : E → Prop
  | base {q : E} : q ∈ Q → Forced L Q q
  | step {y : E} {j : J} {b : Bool} : Forced L Q y → ⟪y, L j b⟫_ℝ = 0 → Forced L Q (L j (!b))

/-- The base `f` has one of the rays `X`, `A`, `B` (given by unit vectors) as a slot. -/
def Contains (f : Fin 3 → E) (v : E) : Prop := ∃ i, f i = v ∨ f i = -v

/-- **`X` can be selected while every base of the list is met**: one slot of each base, no two at a right angle, and none at a right angle to `X`
(so a base with the slot `X` is met by `X`). -/
def Selectable (X : E) {ι : Type} (F : ι → Fin 3 → E) : Prop :=
  ∃ c : ι → Fin 3, (∀ k, ⟪X, F k (c k)⟫_ℝ ≠ 0) ∧ ∀ k l, ⟪F k (c k), F l (c l)⟫_ℝ ≠ 0

end StarsAndBases
