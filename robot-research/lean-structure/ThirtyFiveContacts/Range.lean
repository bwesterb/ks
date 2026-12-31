import ThirtyFiveContacts.Core

/-! # Section 2 of the text: the range of heights and the monotonicity that `frame.cpp` uses

Not needed for the main theorems.  These are the analytic facts behind the grid sum: a clash needs both heights in
`(7/16, 15/16)`, and for a fixed spin and a fixed relative angle a winning height can be rounded up. -/

open Set

namespace ThirtyFiveContacts

lemma red_mem (r : ℝ) : red r ∈ Ico 0 (Real.pi / 2) := by
  have := toIcoMod_mem_Ico (half_pos Real.pi_pos) 0 r
  rwa [zero_add] at this

/-- **A height that wins exceeds `7/16`.** -/
theorem height_gt {t ψ r : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hr : r ∈ Icc 0 (Real.pi / 2)) (h : Test t ψ r) : 7 / 16 < t := by
  by_contra hc
  have hc := not_lt.1 hc
  have hπ := Real.pi_pos
  have k1 : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr.1], hr.2⟩
  have k2 : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr.1 (by linarith [hr.2])
  have L2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have L0 := Real.sqrt_nonneg (1 - t ^ 2)
  have e : ε = 81 / 1000 := rfl
  have b1 := Real.neg_one_le_cos (ψ + 6 * v t r)
  have b2 := Real.neg_one_le_cos (ψ - 6 * v t (Real.pi / 2 - r))
  have b3 := Real.cos_le_one ψ
  obtain ⟨g1, g2⟩ := h
  rw [e] at g1 g2
  have u1 : √(1 - t ^ 2) * Real.cos r < 3 / 5 := by linarith
  have u2 : √(1 - t ^ 2) * Real.sin r < 3 / 5 := by linarith
  have q1 := pow_lt_pow_left₀ u1 (mul_nonneg L0 k1) two_ne_zero
  have q2 := pow_lt_pow_left₀ u2 (mul_nonneg L0 k2) two_ne_zero
  have s : (√(1 - t ^ 2) * Real.cos r) ^ 2 + (√(1 - t ^ 2) * Real.sin r) ^ 2 = 1 - t ^ 2 := by
    linear_combination √(1 - t ^ 2) ^ 2 * Real.sin_sq_add_cos_sq r + L2
  have t2 : t ^ 2 ≤ (7 / 16) ^ 2 := pow_le_pow_left₀ h0 hc 2
  norm_num at q1 q2 t2
  linarith

/-- **In a clash both heights are in `(7/16, 15/16)`.** -/
theorem heights {a b t s ψ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) (Real.pi / 2)) (h : Tests a b t s ψ) :
    t ∈ Ioo (7 / 16) (15 / 16) ∧ √(1 - t ^ 2) * Real.cos s ∈ Ioo (7 / 16) (15 / 16) := by
  obtain ⟨Y0, -, -⟩ := height_y ht hs
  have a1 := height_gt ht.1.le ht.2.le (Ico_subset_Icc_self (red_mem _)) h.1
  have a2 := height_gt Y0.1.le Y0.2.le (Ico_subset_Icc_self (red_mem _)) h.2
  have L2 := (root ht).2
  have le : (√(1 - t ^ 2) * Real.cos s) ^ 2 ≤ 1 - t ^ 2 := by
    rw [mul_pow, L2]; exact mul_le_of_le_one_right (by nlinarith [ht.1, ht.2]) (by nlinarith [Real.sin_sq_add_cos_sq s])
  refine ⟨⟨a1, ?_⟩, a2, ?_⟩ <;> · by_contra hc; have hc := not_lt.1 hc; nlinarith

lemma v_mem {t r : ℝ} (ht : 0 < t) (hr : r ∈ Icc 0 (Real.pi / 2)) : v t r ∈ Icc 0 (Real.pi / 2) := by
  have k1 : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr.1, Real.pi_pos], hr.2⟩
  have k2 : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr.1 (by linarith [hr.2, Real.pi_pos])
  exact ⟨Complex.arg_nonneg_iff.2 k2, (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 (mul_nonneg ht.le k1))).2⟩

/-- `v` changes slowly with the height: `|∂v/∂t| ≤ 1/(2t)`. -/
theorem v_diff {t₁ t₂ r : ℝ} (h1 : 0 < t₁) (h2 : t₁ ≤ t₂) (hr : r ∈ Icc 0 (Real.pi / 2)) :
    v t₂ r ≤ v t₁ r ∧ v t₁ r - v t₂ r ≤ (t₂ - t₁) / (2 * t₁) := by
  have h0 : 0 < t₂ := by linarith
  have k1 : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr.1, Real.pi_pos], hr.2⟩
  have k2 : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr.1 (by linarith [hr.2, Real.pi_pos])
  obtain ⟨R, hR, e1, e2⟩ := v_polar (r := r) h1.ne'
  obtain ⟨R', hR', e1', e2'⟩ := v_polar (r := r) h0.ne'
  have m := v_mem h1 hr
  have m' := v_mem h0 hr
  set a := v t₁ r
  set b := v t₂ r
  have s1 : R * R' * Real.sin (a - b) = (t₂ - t₁) * (Real.sin r * Real.cos r) := by
    rw [Real.sin_sub, show R * R' * (Real.sin a * Real.cos b - Real.cos a * Real.sin b) =
      (R * Real.sin a) * (R' * Real.cos b) - (R * Real.cos a) * (R' * Real.sin b) by ring, ← e1, ← e2, ← e1', ← e2']; ring
  have c1 : R * R' * Real.cos (a - b) = t₁ * t₂ * Real.cos r ^ 2 + Real.sin r ^ 2 := by
    rw [Real.cos_sub, show R * R' * (Real.cos a * Real.cos b + Real.sin a * Real.sin b) =
      (R * Real.cos a) * (R' * Real.cos b) + (R * Real.sin a) * (R' * Real.sin b) by ring, ← e1, ← e2, ← e1', ← e2']; ring
  have RR := mul_pos hR hR'
  have sc := mul_nonneg k2 k1
  have cpos : 0 < t₁ * t₂ * Real.cos r ^ 2 + Real.sin r ^ 2 := by
    rcases k1.eq_or_lt with q | q
    · have := Real.sin_sq_add_cos_sq r; rw [← q] at this ⊢; nlinarith
    · have : 0 < t₁ * t₂ * Real.cos r ^ 2 := by positivity
      nlinarith [sq_nonneg (Real.sin r)]
  have hc : 0 < Real.cos (a - b) := by rw [← c1] at cpos; exact pos_of_mul_pos_right cpos RR.le
  have hs : 0 ≤ Real.sin (a - b) := by
    have : 0 ≤ R * R' * Real.sin (a - b) := by rw [s1]; exact mul_nonneg (by linarith) sc
    exact nonneg_of_mul_nonneg_right this RR
  have x0 : 0 ≤ a - b := by
    by_contra q
    have := Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 q) (by linarith [m.1, m'.2, Real.pi_pos])
    linarith
  have x1 : a - b < Real.pi / 2 := lt_of_le_of_ne (by linarith [m.2, m'.1]) fun q => by rw [q, Real.cos_pi_div_two] at hc; exact hc.false
  refine ⟨by linarith, (Real.le_tan x0 x1).trans ?_⟩
  rw [Real.tan_eq_sin_div_cos, ← mul_div_mul_left _ _ RR.ne', s1, c1, div_le_div_iff₀ cpos (by linarith), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have := mul_nonneg (mul_nonneg h1.le (sub_nonneg.2 h2)) (sq_nonneg (Real.cos r))
  nlinarith [sq_nonneg (t₁ * Real.cos r - Real.sin r)]

/-- **Monotonicity**: for a fixed spin and a fixed relative angle a win stays a win at every greater height. -/
theorem test_mono {t₁ t₂ ψ r : ℝ} (h1 : 3 * ε ≤ t₁) (h2 : t₁ ≤ t₂) (h3 : t₂ ≤ 1) (hr : r ∈ Icc 0 (Real.pi / 2)) (h : Test t₁ ψ r) :
    Test t₂ ψ r := by
  have hπ := Real.pi_pos
  have t0 : 0 < t₁ := lt_of_lt_of_le (by unfold ε; norm_num) h1
  have e0 : 0 < ε := ε_pos
  have hr' : Real.pi / 2 - r ∈ Icc 0 (Real.pi / 2) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have k1 : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr.1], hr.2⟩
  have k2 : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr.1 (by linarith [hr.2])
  have L : √(1 - t₂ ^ 2) ≤ √(1 - t₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have lip : ∀ a b : ℝ, Real.cos a - Real.cos b ≤ |a - b| := fun a b => (le_abs_self _).trans (Real.abs_cos_sub_cos_le a b)
  have bd : ε * (6 * ((t₂ - t₁) / (2 * t₁))) ≤ t₂ - t₁ := by
    rw [show ε * (6 * ((t₂ - t₁) / (2 * t₁))) = 3 * ε / t₁ * (t₂ - t₁) by field_simp; ring]
    exact mul_le_of_le_one_left (by linarith) ((div_le_one t0).2 h1)
  have key : ∀ ρ ∈ Icc 0 (Real.pi / 2), |6 * (v t₂ ρ - v t₁ ρ)| ≤ 6 * ((t₂ - t₁) / (2 * t₁)) := fun ρ hρ => by
    obtain ⟨q1, q2⟩ := v_diff t0 h2 hρ
    rw [abs_mul, abs_of_nonpos (by linarith : v t₂ ρ - v t₁ ρ ≤ 0), abs_of_pos (by norm_num : (0:ℝ) < 6)]; linarith
  obtain ⟨g1, g2⟩ := h
  constructor
  · have a1 := (lip (ψ + 6 * v t₂ r) (ψ + 6 * v t₁ r))
    rw [show ψ + 6 * v t₂ r - (ψ + 6 * v t₁ r) = 6 * (v t₂ r - v t₁ r) by ring] at a1
    replace a1 := a1.trans (key r hr)
    have a2 := (mul_le_mul_of_nonneg_left a1 e0.le).trans bd
    have a3 := mul_le_mul_of_nonneg_right L k1
    linarith
  · have a1 := (lip (ψ - 6 * v t₂ (Real.pi / 2 - r)) (ψ - 6 * v t₁ (Real.pi / 2 - r)))
    rw [show ψ - 6 * v t₂ (Real.pi / 2 - r) - (ψ - 6 * v t₁ (Real.pi / 2 - r)) = -(6 * (v t₂ (Real.pi / 2 - r) - v t₁ (Real.pi / 2 - r))) by ring,
      abs_neg] at a1
    replace a1 := a1.trans (key _ hr')
    have a2 := (mul_le_mul_of_nonneg_left a1 e0.le).trans bd
    have a3 := mul_le_mul_of_nonneg_right L k2
    linarith

end ThirtyFiveContacts
