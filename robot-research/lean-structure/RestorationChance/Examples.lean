import RestorationChance.Main

/-! # The table of `RestoredHoles` from the integral, and a point of the region -/

open TriangleRules FrameCover HoleLimits RestoredHoles MeasureTheory

namespace RestorationChance

/-- The tables of `RestoredHoles.RestTable`, word for word, with the chance of the event replaced by the integral of section 7. -/
structure IntTable (U : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (c45 c30 : ℝ) (w : ℝ → ℝ) : Prop where
  lower : Lower F
  line45 : ∀ t, 0 ≤ t → U t ≤ U (Real.pi / 4) + c45 * (t - Real.pi / 4)
  line30 : ∀ t, 0 ≤ t → U t ≤ U (Real.pi / 6) + c30 * (t - Real.pi / 6)
  w_nonneg : ∀ t, 0 ≤ w t
  w_le : ∀ t, w t ≤ 280 * mil
  w_low : ∀ A t, Real.pi / 18 ≤ A → A < Real.pi / 2 → 0 < t → t < Real.pi / 3 →
    w t ≤ F (min A (Real.pi / 3)) t + (U (Real.pi / 4) + c45 * (A - Real.pi / 4) - U A) / 4
  w_high : ∀ A t, Real.pi / 18 ≤ A → A < Real.pi / 2 → Real.pi / 3 ≤ t → t < Real.pi / 2 →
    w t ≤ (U (Real.pi / 4) + c45 * (A - Real.pi / 4) - U A) / 4
  half : ∀ r s t, 0 < r → 0 < s → 0 < t → r + s + t = Real.pi / 2 → ∀ a d, a ≤ 2 → d ≤ 2 → ∀ b c : ℕ, (b = 0 ∨ b = 2) → (c = 0 ∨ c = 2) →
    (276 * (b + c) + endTable a d) * mil ≤ (U (Real.pi / 6) + c30 * (r - Real.pi / 6) - U r) + (U (Real.pi / 6) + c30 * (s - Real.pi / 6) - U s) +
      (U (Real.pi / 6) + c30 * (t - Real.pi / 6) - U t) + (a + b) * w r + (b + c) * w s + (c + d) * w t

theorem table {U : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {c45 c30 : ℝ} {w : ℝ → ℝ} (h : IntTable U F c45 c30 w) : RestTable U F c45 c30 w :=
  ⟨chance h.lower, h.line45, h.line30, h.w_nonneg, h.w_le, h.w_low, h.w_high, h.half⟩

/-- The region is not empty: `p = 3/5`, `q = 9/10`, `u = 19/20` at the gaps 45° and 30°. -/
theorem region_point : Region (Real.pi / 4) (Real.pi / 6) (3 / 5) (9 / 10) (19 / 20) := by
  have hv : vv (3 / 5) (9 / 10) (19 / 20) = 43 / 90 := by unfold vv; norm_num
  have R1 : RR (3 / 5) (9 / 10) < 3 / 2 := by unfold RR; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have W1 : WW (3 / 5) (9 / 10) (19 / 20) < 3 / 2 := by unfold WW; rw [hv, Real.sqrt_lt' (by norm_num)]; norm_num
  have W2 : 7 / 5 < WW (3 / 5) (9 / 10) (19 / 20) := by unfold WW; rw [hv, Real.lt_sqrt (by norm_num)]; norm_num
  have t : 17 / 100 < Real.tan (Real.pi / 18) := by
    have := Real.lt_tan (x := Real.pi / 18) (by positivity) (by linarith [Real.pi_pos])
    linarith [Real.pi_gt_d2]
  have s1 : 17 / 10 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : √3 < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have t1 : 1 / 2 < 1 / √3 := by rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have t2 : 1 / √3 < 3 / 5 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  constructor
  any_goals (first | rw [hv] | skip)
  any_goals norm_num
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · unfold DD; rw [hv]; norm_num
  · have D : DD (3 / 5) (9 / 10) (19 / 20) = 106237 / 108000 := by unfold DD; rw [hv]; norm_num
    rw [D, ← one_div, div_lt_iff₀ (by norm_num)]; linarith
  · rw [← one_div, lt_div_iff₀ (by norm_num)]; linarith

end RestorationChance
