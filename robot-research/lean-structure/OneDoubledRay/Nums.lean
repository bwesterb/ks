import LayersOfWeight.Main
import EdgeAdditions.Estimate

/-!
# The numbers of math-model 107zo (the table of section 1)

`line d`: the line through `(4, p 4)` and `(6, p 6)`.
-/

open Set

namespace OneDoubledRay

open Independent WeightedCircle LayersOfWeight EdgeAdditions

/-- `L`. -/
noncomputable def line (d : ℝ) : ℝ := pp 4 + (d - 4) * ((pp 6 - pp 4) / 2)

/-- `p - L`. -/
noncomputable def gain (d : ℝ) : ℝ := pp d - line d

theorem p4 : 0.30222797 ≤ pp 4 ∧ pp 4 ≤ 0.3022288 := by
  constructor
  · have := pp_ge (d := 4) (c := 1 - 0.30222797) (L := 3.14159 ^ 2 / (2 * 4) ^ 2) (H := 3.1416 ^ 2 / (2 * 4) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have := pp_le (d := 4) (c := 1 - 0.3022288) (L := 3.14159 ^ 2 / (2 * 4) ^ 2) (H := 3.1416 ^ 2 / (2 * 4) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith

theorem p6 : 0.29698054 ≤ pp 6 ∧ pp 6 ≤ 0.2969808 := by
  constructor
  · have := pp_ge (d := 6) (c := 1 - 0.29698054) (L := 3.14159 ^ 2 / (2 * 6) ^ 2) (H := 3.1416 ^ 2 / (2 * 6) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have := pp_le (d := 6) (c := 1 - 0.2969808) (L := 3.14159 ^ 2 / (2 * 6) ^ 2) (H := 3.1416 ^ 2 / (2 * 6) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith

theorem p5 : 0.29881001 ≤ pp 5 := by
  have := pp_ge (d := 5) (c := 1 - 0.29881001) (L := 3.14159 ^ 2 / (2 * 5) ^ 2) (H := 3.1416 ^ 2 / (2 * 5) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem p3 : 0.3098 ≤ pp 3 := by
  have := pp_ge (d := 3) (c := 1 - 0.3098) (L := 3.14159 ^ 2 / (2 * 3) ^ 2) (H := 3.1416 ^ 2 / (2 * 3) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem p7 : 0.29588 ≤ pp 7 := by
  have := pp_ge (d := 7) (c := 1 - 0.29588) (L := 3.14159 ^ 2 / (2 * 7) ^ 2) (H := 3.1416 ^ 2 / (2 * 7) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem p72 : 0.30518 ≤ pp (7 / 2) := by
  have := pp_ge (d := 7 / 2) (c := 1 - 0.30518) (L := 3.14159 ^ 2 / (2 * (7 / 2)) ^ 2) (H := 3.1416 ^ 2 / (2 * (7 / 2)) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem p92 : 0.300227 ≤ pp (9 / 2) := by
  have := pp_ge (d := 9 / 2) (c := 1 - 0.300227) (L := 3.14159 ^ 2 / (2 * (9 / 2)) ^ 2) (H := 3.1416 ^ 2 / (2 * (9 / 2)) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem p112 : 0.297768 ≤ pp (11 / 2) := by
  have := pp_ge (d := 11 / 2) (c := 1 - 0.297768) (L := 3.14159 ^ 2 / (2 * (11 / 2)) ^ 2) (H := 3.1416 ^ 2 / (2 * (11 / 2)) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem gain_four : gain 4 = 0 := by unfold gain line; ring
theorem gain_six : gain 6 = 0 := by unfold gain line; ring

/-- `p - L` is convex. -/
theorem gain_conv {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1) : gain (s * a + t * b) ≤ s * gain a + t * gain b := by
  have := conv ha hb hs ht st
  unfold gain line
  have e : pp 4 + (s * a + t * b - 4) * ((pp 6 - pp 4) / 2) = s * (pp 4 + (a - 4) * ((pp 6 - pp 4) / 2)) + t * (pp 4 + (b - 4) * ((pp 6 - pp 4) / 2)) := by
    linear_combination (-(pp 4) + 4 * ((pp 6 - pp 4) / 2)) * st
  rw [e]; linarith

/-- Left of 4: at least the value at any point between, in proportion. -/
theorem gain_left {y a : ℝ} (y0 : 0 ≤ y) (ya : y ≤ a) (a4 : a < 4) : (4 - y) * gain a ≤ (4 - a) * gain y := by
  have h : 0 < 4 - y := by linarith
  have c := gain_conv (a := y) (b := 4) (s := (4 - a) / (4 - y)) (t := (a - y) / (4 - y)) y0 (by norm_num) (div_nonneg (by linarith) h.le) (div_nonneg (by linarith) h.le)
    (by rw [← add_div]; exact (div_eq_one_iff_eq h.ne').2 (by ring))
  rw [show (4 - a) / (4 - y) * y + (a - y) / (4 - y) * 4 = a by field_simp; ring, gain_four, mul_zero, add_zero, div_mul_eq_mul_div, le_div_iff₀ h] at c
  linarith

theorem gain_right {y a : ℝ} (ya : a ≤ y) (a6 : 6 < a) : (y - 6) * gain a ≤ (a - 6) * gain y := by
  have h : 0 < y - 6 := by linarith
  have c := gain_conv (a := y) (b := 6) (s := (a - 6) / (y - 6)) (t := (y - a) / (y - 6)) (by linarith) (by norm_num) (div_nonneg (by linarith) h.le) (div_nonneg (by linarith) h.le)
    (by rw [← add_div]; exact (div_eq_one_iff_eq h.ne').2 (by ring))
  rw [show (a - 6) / (y - 6) * y + (y - a) / (y - 6) * 6 = a by field_simp; ring, gain_six, mul_zero, add_zero, div_mul_eq_mul_div, le_div_iff₀ h] at c
  linarith

theorem gain_three : 0.0049 ≤ gain 3 := by unfold gain line; have := p3; have := p4; have := p6; linarith
theorem gain_seven : 0.0015 ≤ gain 7 := by unfold gain line; have := p7; have := p4; have := p6; linarith
theorem gain_half7 : 0.0016 ≤ gain (7 / 2) := by unfold gain line; have := p72; have := p4; have := p6; linarith

theorem gain_le_three {y : ℝ} (y0 : 0 ≤ y) (h : y ≤ 3) : 0.0049 ≤ gain y := by
  have := gain_left y0 h (by norm_num); have := gain_three; nlinarith

theorem gain_le_half7 {y : ℝ} (y0 : 0 ≤ y) (h : y ≤ 7 / 2) : 0.0016 ≤ gain y := by
  have := gain_left y0 h (by norm_num); have := gain_half7; nlinarith

theorem gain_ge_seven {y : ℝ} (h : 7 ≤ y) : 0.0015 ≤ gain y := by
  have := gain_right h (by norm_num); have := gain_seven; nlinarith

/-- `2 (p (d/2) - L (d/2)) ≥ -0.0016` for every degree `d`. -/
theorem gain_half (d : ℕ) : -0.0008 ≤ gain (d / 2) := by
  have a := p4; have b := p6
  rcases (by omega : d ≤ 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ 14 ≤ d) with h | rfl | rfl | rfl | rfl | rfl | rfl | h
  · have h' : (d:ℝ) ≤ 7 := by exact_mod_cast h
    have := gain_le_half7 (y := (d:ℝ) / 2) (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (by linarith)
    linarith
  · rw [show ((8:ℕ):ℝ) / 2 = 4 by norm_num, gain_four]; norm_num
  · rw [show ((9:ℕ):ℝ) / 2 = 9 / 2 by norm_num]; unfold gain line; have := p92; linarith
  · rw [show ((10:ℕ):ℝ) / 2 = 5 by norm_num]; unfold gain line; have := p5; linarith
  · rw [show ((11:ℕ):ℝ) / 2 = 11 / 2 by norm_num]; unfold gain line; have := p112; linarith
  · rw [show ((12:ℕ):ℝ) / 2 = 6 by norm_num, gain_six]; norm_num
  · -- between 6 and 7: convexity through 5
    have c := gain_conv (a := 11 / 2) (b := ((13:ℕ):ℝ) / 2) (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1:ℝ) / 2 * (11 / 2) + 1 / 2 * (((13:ℕ):ℝ) / 2) = 6 by norm_num, gain_six] at c
    have c2 := gain_conv (a := 4) (b := 6) (s := 1 / 4) (t := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1:ℝ) / 4 * 4 + 3 / 4 * 6 = 11 / 2 by norm_num, gain_six, gain_four] at c2
    linarith
  · have h' : (14:ℝ) ≤ d := by exact_mod_cast h
    have := gain_ge_seven (y := (d:ℝ) / 2) (by linarith)
    linarith

/-- The deficit at 72 right angles and six uncovered rays is at most 896 millionths. -/
theorem deficit : 9 - 0.000896 ≤ 30 * line (24 / 5) - 6 * (line 5 - pp 5) := by
  have a := p4; have b := p6; have c := p5
  unfold line; linarith

theorem slope : 0.0026 ≤ -((pp 6 - pp 4) / 2) := by have a := p4; have b := p6; linarith

/-! ### The charge of a gap below seven degrees -/

theorem gg_sq (u : ℝ) : gg u ^ 2 = Real.cos u ^ 2 / (1 + Real.cos u ^ 2) := by
  unfold gg; rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]

theorem ft_seven : ft (7 * Real.pi / 180) ≤ 7 / 180 * (1 / √2) := by
  have hπ := Real.pi_pos
  have := (slope_le (s := 0) (t := 7 * Real.pi / 180) le_rfl (by positivity) (by linarith)).1
  rw [ft_zero, zero_div, show gg 0 = 1 / √2 by unfold gg; norm_num] at this
  refine le_trans (by linarith) (le_trans this (le_of_eq ?_))
  field_simp; ring

theorem short_gap {t g : ℝ} (hg : g = Real.pi / 4 ∨ g = Real.pi / 6) (t0 : 0 ≤ t) (h : t < 7 * Real.pi / 180) : 0.000897 ≤ charge t g := by
  have hπ := Real.pi_pos
  have f7 := ft_seven
  have r := root
  have tan7 : 7 * Real.pi / 180 ≤ g := by rcases hg with rfl | rfl <;> linarith
  refine le_trans ?_ (charge_anti t0 h.le tan7 (by rcases hg with rfl | rfl <;> linarith))
  unfold charge
  rcases hg with rfl | rfl
  · have f : ft (Real.pi / 4) = (1 - pp 4) / 4 := by unfold pp; rw [ite_eq_left (by norm_num)]; ring
    have g1 : gg (Real.pi / 4 / 2) ≤ 0.6788 := by
      refine (sq_le_sq₀ (gg_nonneg _) (by norm_num)).1 ?_
      rw [gg_sq, show Real.pi / 4 / 2 = Real.pi / 8 by ring, Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]
      have s2 : √2 ≤ 1.4143 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg 2]
    have e : (7 * Real.pi / 180 - Real.pi / 4) * (gg (Real.pi / 4 / 2) / Real.pi) = -(38 / 180) * gg (Real.pi / 4 / 2) := by field_simp; ring
    rw [f, e]; have := p4; linarith
  · have f : ft (Real.pi / 6) = (1 - pp 6) / 6 := by unfold pp; rw [ite_eq_left (by norm_num)]; ring
    have g1 : gg (Real.pi / 6 / 2) ≤ 0.694748 := by
      refine (sq_le_sq₀ (gg_nonneg _) (by norm_num)).1 ?_
      have c : Real.cos (Real.pi / 6 / 2) ^ 2 = (2 + √3) / 4 := by
        rw [Real.cos_sq, show 2 * (Real.pi / 6 / 2) = Real.pi / 6 by ring, Real.cos_pi_div_six]; ring
      rw [gg_sq, c]
      have s3 : √3 ≤ 1.7320509 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg 3]
    have e : (7 * Real.pi / 180 - Real.pi / 6) * (gg (Real.pi / 6 / 2) / Real.pi) = -(23 / 180) * gg (Real.pi / 6 / 2) := by field_simp; ring
    rw [f, e]; have := p6; linarith

end OneDoubledRay
