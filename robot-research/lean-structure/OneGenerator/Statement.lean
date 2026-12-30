import CosineField.Statement

/-!
# KS systems whose coordinates are signed powers of one number: definitions

math-model 049, "Which geometric progressions support a real KS set?".

From `lean-rules`: `E` (Euclidean 3-space with its standard axes) and `IsKS x`: the vectors `x v`,
`v : V`, are a Kochen-Specker system (nonzero, on different lines, no colouring).
From `CosineField`: `coord e p i`, `ratios x e`, `gamma x e` (the group `Γ`), `coordField x e`,
for any orthogonal frame `e`.

Lengths of vectors never matter.
-/

open scoped InnerProductSpace
open TriangleRules

namespace OneGenerator

/-- The set `X(t)`: all ratios of two nonzero coordinates of the vector are `± tⁿ`, `n` an integer. -/
def InProg (t : ℝ) (p : E) : Prop :=
  ∀ i j, p i ≠ 0 → p j ≠ 0 → ∃ n : ℤ, |p i / p j| = t ^ n

/-- The larger set `Y(t)`: the condition is asked only of vectors without a coordinate 0.  All
vectors in a coordinate plane are in `Y(t)`, whatever their ratio. -/
def InProgInterior (t : ℝ) (p : E) : Prop :=
  (∀ i, p i ≠ 0) → InProg t p

/-- Condition (1): `t^a + t^b = 1` for positive integers `a`, `b`, both even or both odd. -/
def SameParity (t : ℝ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a % 2 = b % 2 ∧ t ^ a + t ^ b = 1

/-- `c` is a colouring (set of the 1s) of all vectors in the set `X`: it depends on the line only,
no two orthogonal vectors are in `c`, every orthogonal base from `X` has a member in `c`. -/
structure IsColouring (X : Set E) (c : Set E) : Prop where
  smul : ∀ p, ∀ r : ℝ, r ≠ 0 → (r • p ∈ c ↔ p ∈ c)
  orth : ∀ p ∈ c, ∀ q ∈ c, ⟪p, q⟫_ℝ ≠ 0
  base : ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, p ≠ 0 → q ≠ 0 → r ≠ 0 →
    ⟪p, q⟫_ℝ = 0 → ⟪p, r⟫_ℝ = 0 → ⟪q, r⟫_ℝ = 0 → p ∈ c ∨ q ∈ c ∨ r ∈ c

/-- The powers of `t` with integer exponents. -/
def powers (t : ℝ) : Set ℝ := {r | ∃ n : ℤ, r = t ^ n}

/-- Every embedding of the field `K` into the complex numbers has real values. -/
def AllReal (K : Subfield ℝ) : Prop := ∀ (f : K →+* ℂ) (z : K), (f z).im = 0

end OneGenerator
