import CapCircles.Cosine
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The slack of a half with a gap above 45 degrees

`loss t` is the share `f(t) = (2/π) asin(sin(t/2)/√2)` of 077b, `fullLoss k = G(k) = k f(π/(2k))`.
-/

open Real

namespace EveryRay

/-- `f(t) = (2/π) asin(sin(t/2)/√2)` of 077 and 077b. -/
noncomputable def loss (t : ℝ) : ℝ := 2 / π * arcsin (sin (t / 2) / √2)

/-- `G(k) = k f(π/(2k))`: the loss of a half with `k` equal gaps. -/
noncomputable def fullLoss (k : ℕ) : ℝ := k * loss (π / (2 * k))

/-- The derivative of `loss`. -/
noncomputable def slope (t : ℝ) : ℝ := 1 / π * (cos (t / 2) / √(1 + cos (t / 2) ^ 2))

theorem loss_deriv (t : ℝ) : HasDerivAt loss (slope t) t := by
  have s2 : (0 : ℝ) < √2 := by positivity
  have sq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hlt : (sin (t / 2) / √2) ^ 2 < 1 := by
    rw [div_pow, sq2]; nlinarith [sin_sq_le_one (t / 2)]
  have h1 : sin (t / 2) / √2 ≠ -1 := by intro h; rw [h] at hlt; norm_num at hlt
  have h2 : sin (t / 2) / √2 ≠ 1 := by intro h; rw [h] at hlt; norm_num at hlt
  have hd : HasDerivAt (fun t : ℝ => sin (t / 2) / √2) (cos (t / 2) * (1 / 2) / √2) t :=
    (((hasDerivAt_id t).div_const 2).sin).div_const _
  have := ((hasDerivAt_arcsin h1 h2).comp t hd).const_mul (2 / π)
  refine this.congr_deriv ?_
  have e : 1 - (sin (t / 2) / √2) ^ 2 = (1 + cos (t / 2) ^ 2) / 2 := by
    rw [div_pow, sq2]; have := sin_sq_add_cos_sq (t / 2); linarith
  rw [e, sqrt_div (by positivity), slope]
  have : 0 < √(1 + cos (t / 2) ^ 2) := by positivity
  field_simp

theorem slope_anti {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ π / 2) : slope t ≤ slope s := by
  have hp := pi_pos
  unfold slope
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have c1 : cos (t / 2) ≤ cos (s / 2) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have c0 : 0 ≤ cos (t / 2) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have c0' : 0 ≤ cos (s / 2) := c0.trans c1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  nlinarith [pow_le_pow_left₀ c0 c1 2]

/-- Tangents lie above `loss` on `[0, π/2]`. -/
theorem tangent {c t : ℝ} (hc : 0 ≤ c) (hc' : c ≤ π / 2) (ht : 0 ≤ t) (ht' : t ≤ π / 2) :
    loss t ≤ loss c + slope c * (t - c) := by
  have con : ∀ s, ContinuousAt loss s := fun s => (loss_deriv s).continuousAt
  rcases lt_trichotomy t c with h | rfl | h
  · obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope loss slope h (fun s _ => (con s).continuousWithinAt) fun s _ => loss_deriv s
    have := slope_anti (ht.trans hs.1.le) hs.2.le hc'
    rw [e, le_div_iff₀ (by linarith)] at this
    linarith
  · simp
  · obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope loss slope h (fun s _ => (con s).continuousWithinAt) fun s _ => loss_deriv s
    have := slope_anti hc hs.1.le (hs.2.le.trans ht')
    rw [e, div_le_iff₀ (by linarith)] at this
    linarith

/-! ### Numbers -/

theorem arcsin_ge {t y : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (y1 : y ≤ 1) (h : t - t ^ 3 / 6 + t ^ 5 / 120 ≤ y) : t ≤ arcsin y := by
  have hp := pi_gt_three
  have hs := (CapCircles.taylor 2).2 t h0
  simp only [CapCircles.sinSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs
  have h0' : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  rw [le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨by linarith, y1⟩]
  linarith

theorem arcsin_le {t y : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (y0 : 0 ≤ y) (h : y ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) : arcsin y ≤ t := by
  have hp := pi_gt_three
  have hs := (CapCircles.taylor 3).2 t h0
  simp only [CapCircles.sinSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs
  have h1' := sin_le_one t
  rw [arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
  linarith

/-- The square of the argument of the arc sine. -/
theorem arg_sq (a : ℝ) : (sin (a / 2) / √2) ^ 2 = (1 - cos a) / 4 := by
  have sq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have := cos_sq (a / 2)
  rw [div_pow, sq2, sin_sq, this]; ring_nf

theorem arg_nonneg {a : ℝ} (h : 0 ≤ a) (h' : a ≤ π) : 0 ≤ sin (a / 2) / √2 :=
  div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (sqrt_nonneg _)

theorem num3 : 0.18405 ≤ arcsin (sin (π / 6 / 2) / √2) := by
  have hp := pi_pos
  have e := arg_sq (π / 6)
  have n := arg_nonneg (a := π / 6) (by linarith) (by linarith)
  rw [cos_pi_div_six] at e
  have h3 : √3 ≤ 1.7320508076 := by rw [sqrt_le_left (by norm_num)]; norm_num
  apply arcsin_ge (by norm_num) (by norm_num)
  · by_contra hc; push Not at hc; nlinarith [sqrt_nonneg (3 : ℝ)]
  · apply le_of_sq_le_sq _ n
    rw [e]; norm_num; linarith

theorem num2 : arcsin (sin (π / 4 / 2) / √2) ≤ 0.2740143 := by
  have hp := pi_pos
  have e := arg_sq (π / 4)
  have n := arg_nonneg (a := π / 4) (by linarith) (by linarith)
  rw [cos_pi_div_four] at e
  have h2 : 1.4142135623 ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  apply arcsin_le (by norm_num) (by norm_num) n
  apply le_of_sq_le_sq _ (by norm_num)
  rw [e]; norm_num; linarith

theorem num4 : arcsin (sin (π / 8 / 2) / √2) ≤ 0.1383911 := by
  have hp := pi_pos
  have e := arg_sq (π / 8)
  have n := arg_nonneg (a := π / 8) (by linarith) (by linarith)
  rw [cos_pi_div_eight] at e
  have h2 : 1.4142135623 ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h3 : 1.8477590649 ≤ √(2 + √2) := by rw [le_sqrt (by norm_num) (by positivity)]; norm_num; linarith
  apply arcsin_le (by norm_num) (by norm_num) n
  apply le_of_sq_le_sq _ (by norm_num)
  rw [e]; norm_num; linarith

theorem full2 : fullLoss 2 = 2 * loss (π / 4) := by unfold fullLoss; norm_num
theorem full3 : fullLoss 3 = 3 * loss (π / 6) := by unfold fullLoss; norm_num
theorem full4 : fullLoss 4 = 4 * loss (π / 8) := by unfold fullLoss; norm_num

/-- The constant of the text: `(2G(3) - G(2) - G(4))/2 > 0.000861`. -/
theorem constant : 0.000861 < (2 * fullLoss 3 - fullLoss 2 - fullLoss 4) / 2 := by
  have hp := pi_pos
  have hp' := pi_lt_d6
  have h2 := num2; have h3 := num3; have h4 := num4
  rw [full2, full3, full4]
  unfold loss
  have : (2 * (3 * (2 / π * arcsin (sin (π / 6 / 2) / √2))) - 2 * (2 / π * arcsin (sin (π / 4 / 2) / √2)) -
      4 * (2 / π * arcsin (sin (π / 8 / 2) / √2))) / 2 = (6 * arcsin (sin (π / 6 / 2) / √2) - 2 * arcsin (sin (π / 4 / 2) / √2) -
      4 * arcsin (sin (π / 8 / 2) / √2)) / π := by field_simp; ring
  rw [this, lt_div_iff₀ hp]
  norm_num at *
  linarith

/-- One more gap of 22.5 degrees along the tangent costs less than `G(3) - G(2)`. -/
theorem extra_gap : loss (π / 8) - slope (π / 8) * (π / 8) ≤ fullLoss 3 - fullLoss 2 := by
  have hp := pi_pos
  have hp' := pi_lt_d6
  have hp3 := pi_gt_d6
  have h2 := num2; have h3 := num3; have h4 := num4
  rw [full2, full3]
  have hs : 0.7 ≤ cos (π / 8 / 2) / √(1 + cos (π / 8 / 2) ^ 2) := by
    have c : 0.99 ^ 2 ≤ cos (π / 8 / 2) ^ 2 * (1.03) := by
      have := cos_sq (π / 8 / 2)
      have e : 2 * (π / 8 / 2) = π / 8 := by ring
      rw [e, cos_pi_div_eight] at this
      have h2 : 1.4142135623 ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
      have h3 : 1.8477590649 ≤ √(2 + √2) := by rw [le_sqrt (by norm_num) (by positivity)]; norm_num; linarith
      rw [this]; norm_num; linarith
    have c0 : 0 ≤ cos (π / 8 / 2) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ c0
    rw [mul_pow, sq_sqrt (by positivity)]
    norm_num at c ⊢
    have := cos_sq (π / 8 / 2)
    have e : 2 * (π / 8 / 2) = π / 8 := by ring
    rw [e, cos_pi_div_eight] at this
    have h3 : 1.8477590649 ≤ √(2 + √2) := by
      have h2 : 1.4142135623 ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
      rw [le_sqrt (by norm_num) (by positivity)]; norm_num; linarith
    norm_num at h3
    rw [this]; linarith
  have h5 : slope (π / 8) * (π / 8) ≥ 0.0875 := by
    unfold slope
    have : 1 / π * (cos (π / 8 / 2) / √(1 + cos (π / 8 / 2) ^ 2)) * (π / 8) = (cos (π / 8 / 2) / √(1 + cos (π / 8 / 2) ^ 2)) / 8 := by
      field_simp
    rw [this]; norm_num at hs ⊢; linarith
  have h6 : loss (π / 8) ≤ 0.08811 := by
    unfold loss
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]; norm_num at *; nlinarith
  have h7 : 0.0026 ≤ 3 * loss (π / 6) - 2 * loss (π / 4) := by
    unfold loss
    have : 3 * (2 / π * arcsin (sin (π / 6 / 2) / √2)) - 2 * (2 / π * arcsin (sin (π / 4 / 2) / √2)) =
      (6 * arcsin (sin (π / 6 / 2) / √2) - 4 * arcsin (sin (π / 4 / 2) / √2)) / π := by field_simp; ring
    rw [this, le_div_iff₀ hp]; norm_num at *; nlinarith
  norm_num at *
  linarith

/-- **The slack at an exceptional ray.**  A half (gaps with sum 90 degrees) with at least three gaps, one
of them larger than 45 degrees, loses less than the affine bound of 077b by more than 861 millionths. -/
theorem slack {l : List ℝ} (nn : ∀ t ∈ l, 0 ≤ t) (sum : l.sum = π / 2) (len : 3 ≤ l.length) {t : ℝ} (ht : t ∈ l) (big : π / 4 < t) :
    (l.map loss).sum + 0.000861 < fullLoss 2 + ((l.length : ℝ) - 2) * (fullLoss 3 - fullLoss 2) := by
  have hp := pi_pos
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ht
  have rest : ∀ r : List ℝ, (∀ t ∈ r, 0 ≤ t) → r.sum ≤ π / 2 →
      (r.map loss).sum ≤ r.length * (loss (π / 8) - slope (π / 8) * (π / 8)) + slope (π / 8) * r.sum := by
    intro r
    induction r with
    | nil => simp
    | cons a r ih =>
      intro h1 h2
      have ha := h1 a (by simp)
      have hr : 0 ≤ r.sum := List.sum_nonneg fun t ht => h1 t (by simp [ht])
      rw [List.sum_cons] at h2
      have h3 := ih (fun t ht => h1 t (by simp [ht])) (by linarith)
      have h4 := tangent (c := π / 8) (by linarith) (by linarith) ha (by linarith)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      linarith
  have hr := rest (l₁ ++ l₂) (fun s hs => nn s (by simp at hs ⊢; tauto)) (by
    simp only [List.sum_append, List.sum_cons] at sum ⊢; linarith)
  simp only [List.sum_append, List.sum_cons, List.map_append, List.map_cons, List.length_append, List.length_cons] at *
  have hm : l₁.length + l₂.length = (l₁.length + l₂.length : ℕ) := rfl
  have hk : (2 : ℝ) ≤ (l₁.length : ℝ) + l₂.length := by exact_mod_cast (by omega : 2 ≤ l₁.length + l₂.length)
  have n1 : 0 ≤ l₁.sum := List.sum_nonneg fun s hs => nn s (by simp [hs])
  have n2 : 0 ≤ l₂.sum := List.sum_nonneg fun s hs => nn s (by simp [hs])
  have h1 := tangent (c := π / 4) (by linarith) (by linarith) (nn t (by simp)) (by linarith)
  have h2 := slope_anti (s := π / 8) (t := π / 4) (by linarith) (by linarith) (by linarith)
  have h3 : (slope (π / 4) - slope (π / 8)) * (t - π / 4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left extra_gap (sub_nonneg.2 hk)
  have h5 := constant
  have f2 := full2
  have f4 := full4
  have hs : l₁.sum + l₂.sum = π / 2 - t := by linarith
  rw [hs] at hr
  push_cast at hr ⊢
  nlinarith

end EveryRay
