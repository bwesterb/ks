import SixCycles.Main

/-!
# Stronger forms
-/

open scoped InnerProductSpace

namespace SixCycles

open Classical TriangleRules
open WeightedWinners (Fd)

/-- Two rays on one line: `F = 1`. -/
lemma Fd_line {a : E} {c : ℝ} (ha : a ≠ 0) (hc : c • a ≠ 0) : Fd a (c • a) = 1 := by
  have c0 : c ≠ 0 := fun h => hc (by rw [h, zero_smul])
  have n : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  unfold WeightedWinners.Fd WeightedWinners.cosq
  rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  norm_num

/-- **The ring of six rays without the condition on different lines**: only nonzero vectors, each orthogonal to the next. -/
theorem hexagon_all (r : ZMod 6 → E) (h0 : ∀ i, r i ≠ 0) (ho : ∀ i, ⟪r i, r (i + 1)⟫_ℝ = 0) : 0.92 ≤ ∑ i, Fd (r (i - 1)) (r (i + 1)) := by
  by_cases h : ∀ i, ∀ c : ℝ, r (i + 2) ≠ c • r i
  · exact hexagon r h0 ho h
  · push Not at h
    obtain ⟨i, c, e⟩ := h
    have one : Fd (r ((i + 1) - 1)) (r ((i + 1) + 1)) = 1 := by
      rw [add_sub_cancel_right, show i + 1 + 1 = i + 2 by ring, e]
      exact Fd_line (h0 i) (e ▸ h0 _)
    have := Finset.single_le_sum (f := fun i => Fd (r (i - 1)) (r (i + 1))) (fun _ _ => sq_nonneg _) (Finset.mem_univ (i + 1))
    simp only [one] at this
    linarith

end SixCycles
