import FourMarksNine.Plane

/-!
# Rotating sectors: every ray with fourteen other bases is in an independent set that misses at most one (math-model 107zk): statements

`E` is Euclidean 3-space.  A selection is *independent* if no two of its rays are at a right angle.  No uncolourability and no condition on the number of rays is assumed anywhere.  Nothing here is a hypothesis of the
main theorems. -/

open scoped InnerProductSpace
open TriangleRules Finset

namespace RotatingSectors

/-- The squared projection of the direction of `y` on the direction of `u`. -/
noncomputable def proj (u y : E) : ℝ := ⟪u, y⟫_ℝ ^ 2 / (‖u‖ ^ 2 * ‖y‖ ^ 2)

/-- `S` is independent and compatible with the direction `u`. -/
structure Sel {V : Type} (x : V → E) (u : E) (S : Finset V) : Prop where
  indep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0
  compat : ∀ a ∈ S, ⟪u, x a⟫_ℝ ≠ 0

/-- **The theorem of 107zk**, in the form with weights: for any weights some independent selection compatible with `u` has at least `6400/7463` times the weighted sum of the squared projections on `u`. -/
def Theorem107zk : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (u : E) (w : V → ℝ), (∀ v, x v ≠ 0) → u ≠ 0 → (∀ v, 0 ≤ w v) →
  ∃ S, Sel x u S ∧ 6400 / 7463 * ∑ v, w v * proj u (x v) ≤ ∑ v ∈ S, w v

open Classical in
/-- **The same as a probability distribution** `μ` on the independent selections compatible with `u`, good for all rays at once. -/
def Random : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (u : E), (∀ v, x v ≠ 0) → u ≠ 0 →
  ∃ μ : Finset V → ℝ, (∀ S, 0 ≤ μ S) ∧ ∑ S, μ S = 1 ∧ (∀ S, μ S ≠ 0 → Sel x u S) ∧ ∀ v, 6400 / 7463 * proj u (x v) ≤ ∑ S with v ∈ S, μ S

/-- A base: three rays, pairwise at a right angle. -/
def IsB {V : Type} (x : V → E) (t : Finset V) : Prop := #t = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪x a, x b⟫_ℝ = 0

open Classical in
/-- **Any direction**: an independent selection compatible with `u` meets all but at most one of any fourteen bases. -/
def Fourteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (u : E) (T : Finset (Finset V)), (∀ v, x v ≠ 0) → u ≠ 0 → (∀ t ∈ T, IsB x t) → #T ≤ 14 → ∃ S, Sel x u S ∧ #T ≤ #{t ∈ T | ∃ v ∈ t, v ∈ S} + 1

open Classical in
/-- **Prescribe one**: if at most fourteen bases of a list omit the ray `v₀`, some independent selection that contains `v₀` meets all but at most one base of the list. -/
def Prescribed : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (v₀ : V) (T : Finset (Finset V)), (∀ v, x v ≠ 0) → (∀ t ∈ T, IsB x t) → #{t ∈ T | v₀ ∉ t} ≤ 14 →
  ∃ S : Finset V, v₀ ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ #T ≤ #{t ∈ T | ∃ v ∈ t, v ∈ S} + 1

open Classical in
/-- **Section 4**: `S₀` is independent, `T` are at least three bases it misses.  If for some direction `u` the squared projections of the forbidden slots add up to `δ` with `6 δ ≤ 14 - t`, then `S₀` extends to an independent selection
that meets all but at most one of the bases in `T`.  (The least eigenvalue of the text's `D` is the minimum of this sum over `u`.) -/
def Test : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (S₀ : Finset V) (T : Finset (Finset V)) (u : E), (∀ v, x v ≠ 0) → (∀ a ∈ S₀, ∀ b ∈ S₀, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) → (∀ t ∈ T, IsB x t) → (∀ t ∈ T, ∀ v ∈ S₀, v ∉ t) → 3 ≤ #T → u ≠ 0 →
  6 * ∑ t ∈ T, ∑ v ∈ t with ∃ s ∈ S₀, ⟪x s, x v⟫_ℝ = 0, proj u (x v) ≤ 14 - #T →
  ∃ S, S₀ ⊆ S ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ #T ≤ #{t ∈ T | ∃ v ∈ t, v ∈ S} + 1

end RotatingSectors
