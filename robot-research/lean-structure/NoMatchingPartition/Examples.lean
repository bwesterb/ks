import NoMatchingPartition.Main
import FourAngles.Examples
import FourAngles.Sharp

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules BowTies FourAngles

namespace NoMatchingPartition.Examples

/-- Ray-critical systems with at most 31 rays exist. -/
theorem critical_exists : ∃ (V : Type) (_ : Fintype V) (x : V → E), RayCritical x ∧ Fintype.card V ≤ 31 := by
  obtain ⟨V, i, x, hx, h⟩ := FourAngles.Examples.smallest_exists
  exact ⟨V, i, x, hx.rayCritical, h⟩

/-- Rays with integer coordinates. -/
noncomputable def vecs {n : ℕ} (m : Fin n → Fin 3 → ℤ) (v : Fin n) : E := !₂[(m v 0 : ℝ), (m v 1 : ℝ), (m v 2 : ℝ)]

theorem orth_iff {n : ℕ} (m : Fin n → Fin 3 → ℤ) (v w : Fin n) : Orth (vecs m) v w ↔ m v 0 * m w 0 + m v 1 * m w 1 + m v 2 * m w 2 = 0 := by
  rw [Orth, vecs, vecs, in3]; exact_mod_cast Iff.rfl

theorem rays_of {n : ℕ} (m : Fin n → Fin 3 → ℤ) (h0 : ∀ v, m v 0 * m v 0 + m v 1 * m v 1 + m v 2 * m v 2 ≠ 0)
    (h : ∀ v w, v ≠ w → ¬(m v 0 * m w 1 = m v 1 * m w 0 ∧ m v 0 * m w 2 = m v 2 * m w 0 ∧ m v 1 * m w 2 = m v 2 * m w 1)) : IsRays (vecs m) := by
  refine ⟨fun v e => h0 v ((orth_iff m v v).1 (by rw [Orth, e, inner_zero_left])), fun v w hvw r e => h v w hvw ?_⟩
  have e0 : (m w 0 : ℝ) = r * m v 0 := by simpa [vecs] using congrArg (fun z : E => z 0) e
  have e1 : (m w 1 : ℝ) = r * m v 1 := by simpa [vecs] using congrArg (fun z : E => z 1) e
  have e2 : (m w 2 : ℝ) = r * m v 2 := by simpa [vecs] using congrArg (fun z : E => z 2) e
  refine ⟨?_, ?_, ?_⟩ <;> (have : ∀ a b : ℤ, (a : ℝ) = b → a = b := fun a b h => by exact_mod_cast h) <;> apply this <;> push_cast
  · rw [e0, e1]; ring
  · rw [e0, e2]; ring
  · rw [e1, e2]; ring

/-- `p = s = (1,1,-1)`, `q = t = (1,1,1)`, and the bases `(1,0,0), (0,1,1), (0,-1,1)` and `(0,1,0), (1,0,1), (-1,0,1)`. -/
def m8 : Fin 8 → Fin 3 → ℤ := ![![1, 1, -1], ![1, 1, 1], ![1, 0, 0], ![0, 1, 1], ![0, -1, 1], ![0, 1, 0], ![1, 0, 1], ![-1, 0, 1]]

/-- **Two different contacts are possible as rays**: `p = s` and `q = t`. -/
theorem two_contacts : IsRays (vecs m8) ∧ ContactPartition (vecs m8) {v | v.1 < 2} ![2, 3, 4] ![5, 6, 7] 0 1 0 1 := by
  refine ⟨rays_of _ (by decide) (by decide), ⟨?_, ?_, ?_, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [IsBase, orth_iff, Set.mem_ofPred_eq] <;> decide

/-- The same with `q = (2,1,1)`, `t = (1,2,1)`. -/
def m9 : Fin 9 → Fin 3 → ℤ :=
  ![![1, 1, -1], ![2, 1, 1], ![1, 0, 0], ![0, 1, 1], ![0, -1, 1], ![0, 1, 0], ![1, 0, 1], ![-1, 0, 1], ![1, 2, 1]]

/-- **Three different contacts are possible as rays**: only `p = s`. -/
theorem three_contacts : IsRays (vecs m9) ∧ ContactPartition (vecs m9) {v | v.1 < 2 ∨ v.1 = 8} ![2, 3, 4] ![5, 6, 7] 0 1 0 8 := by
  refine ⟨rays_of _ (by decide) (by decide), ⟨?_, ?_, ?_, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [IsBase, orth_iff, Set.mem_ofPred_eq] <;> decide

end NoMatchingPartition.Examples
