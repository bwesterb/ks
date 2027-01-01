import Smallest.Reduction

/-!
# At most 72 right angles on 29 rays: statements

`E` is Euclidean 3-space.  `orthGraph x` joins two different rays when their vectors are
orthogonal, so `(orthGraph x).edgeFinset.card` is the number of right angles and
`(orthGraph x).degree v` the number of rays at a right angle to ray `v`.
-/

open TriangleRules
open scoped InnerProductSpace

namespace SeventyTwo

/-- Distinct rays: nonzero vectors, no two on the same line through the origin. -/
structure Rays {V : Type} (x : V → E) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v

open Classical in
/-- The number of right angles between the rays. -/
noncomputable def angles {V : Type} [Fintype V] (x : V → E) : ℕ :=
  (orthGraph x).edgeFinset.card

open Classical in
/-- The number of rays at a right angle to ray `v`. -/
noncomputable def deg {V : Type} [Fintype V] (x : V → E) (v : V) : ℕ := (orthGraph x).degree v

/-- **104c**: `328 m ≤ 11 n² + 513 n − 210` for `n ≥ 4` distinct rays with `m` right angles. -/
def Bound : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Rays x → 4 ≤ Fintype.card V →
  (328 * angles x : ℤ) ≤ 11 * (Fintype.card V : ℤ) ^ 2 + 513 * Fintype.card V - 210

/-- **104c (1)**: the sharper form when every ray is at a right angle to three others. -/
def WeightedBound : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (x : V → E), Rays x →
  (∀ v, 3 ≤ deg x v) →
  (328 * angles x : ℤ) + 9 * ∑ v, ((deg x v : ℤ) - 5) * (deg x v - 6) ≤
    11 * (Fintype.card V : ℤ) ^ 2 + 513 * Fintype.card V - 210

/-- The table of 104c: at most `m` right angles on `n` rays. -/
def AtMost (n m : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Rays x →
  Fintype.card V = n → angles x ≤ m

end SeventyTwo
