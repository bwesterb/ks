import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Three contacts between two fixed pieces: definitions

Vectors of `ℝ³` are functions `Fin 3 → ℝ`, `v ⬝ᵥ w` is the usual inner product, and a rotation is a
matrix `R` with `R Rᵀ = 1` and `det R = 1`, acting by `R *ᵥ v`.  Definitions only, no proofs.
-/

open Matrix

namespace ThreeContacts

/-- `v` and `w` are nonzero and span different rays (lines through the origin). -/
def Different (v w : Fin 3 → ℝ) : Prop := v ≠ 0 ∧ w ≠ 0 ∧ ∀ r : ℝ, w ≠ r • v

/-- `v` and `w` span the same ray. -/
def Same (v w : Fin 3 → ℝ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ w = r • v

/-- `f 0, f 1, f 2` is a base (three nonzero, pairwise orthogonal vectors) whose three rays are
blocked by `w 0, w 1, w 2`: `f i ⟂ w i`. -/
structure IsPlacement (w f : Fin 3 → Fin 3 → ℝ) : Prop where
  ne_zero : ∀ i, f i ≠ 0
  base : ∀ i j, i ≠ j → f i ⬝ᵥ f j = 0
  contact : ∀ i, f i ⬝ᵥ w i = 0

/-- The three rays of a base, each with its label. -/
def rays (f : Fin 3 → Fin 3 → ℝ) : Fin 3 → Submodule ℝ (Fin 3 → ℝ) := fun i => ℝ ∙ f i

/-- The rotations of space. -/
def Rotations : Set (Matrix (Fin 3) (Fin 3) ℝ) := {R | R * Rᵀ = 1 ∧ R.det = 1}

/-- The rotations of the second piece `b` that make the three right angles `a i ⟂ R (b i)`. -/
def Contacts (a b : Fin 3 → Fin 3 → ℝ) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {R ∈ Rotations | ∀ i, a i ⬝ᵥ (R *ᵥ b i) = 0}

end ThreeContacts
