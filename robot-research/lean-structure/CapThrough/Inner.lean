import CapThrough.Poly

/-!
# The integral along the moving circle (math-model 107zzh, section 1): the elementary part
-/

open Real MeasureTheory

namespace CapThrough

theorem moments : (∫ θ in (0 : ℝ)..π / 2, cos θ ^ 0) = π / 2 ∧ (∫ θ in (0 : ℝ)..π / 2, cos θ ^ 2) = π / 4 ∧ (∫ θ in (0 : ℝ)..π / 2, cos θ ^ 4) = 3 * π / 16 ∧
    (∫ θ in (0 : ℝ)..π / 2, cos θ ^ 6) = 5 * π / 32 ∧ (∫ θ in (0 : ℝ)..π / 2, cos θ ^ 8) = 35 * π / 256 := by
  have h0 : (∫ θ in (0 : ℝ)..π / 2, cos θ ^ 0) = π / 2 := by simp
  have st : ∀ n : ℕ, (∫ θ in (0 : ℝ)..π / 2, cos θ ^ (n + 2)) = (n + 1) / (n + 2) * ∫ θ in (0 : ℝ)..π / 2, cos θ ^ n := fun n => by
    rw [integral_cos_pow]; simp
  have h2 := st 0; rw [h0] at h2
  have h4 := st 2; rw [show (2 : ℕ) = 0 + 2 from rfl, h2] at h4
  have h6 := st 4; rw [show (4 : ℕ) = 0 + 2 + 2 from rfl, h4] at h6
  have h8 := st 6; rw [show (6 : ℕ) = 0 + 2 + 2 + 2 from rfl, h6] at h8
  refine ⟨h0, h2.trans ?_, h4.trans ?_, h6.trans ?_, h8.trans ?_⟩ <;> push_cast <;> ring

/-- The lower bound for `w / √(1 + w)` with `w = 1 - 2 v`, up to the factor `1 / √2`. -/
noncomputable def low (v : ℝ) : ℝ := 1 - 3 * v / 2 - 5 * v ^ 2 / 8 - 3 * v ^ 3 / 4

theorem low_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2) : low v ≤ √2 * ((1 - 2 * v) / √(1 + (1 - 2 * v))) := by
  have e : √(1 + (1 - 2 * v)) = √2 * √(1 - v) := by rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have p : 0 < √(1 - v) := Real.sqrt_pos.2 (by linarith)
  have s : 0 < √2 := by positivity
  rw [e, show √2 * ((1 - 2 * v) / (√2 * √(1 - v))) = (1 - 2 * v) / √(1 - v) by field_simp, le_div_iff₀ p]
  have a : (1 + v / 2 + 3 * v ^ 2 / 8) * √(1 - v) ≤ 1 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have : (1 + v / 2 + 3 * v ^ 2 / 8) ^ 2 * (1 - v) = 1 - v ^ 3 * (5 / 8 + 15 * v / 64 + 9 * v ^ 2 / 64) := by ring
    rw [this]; have : 0 ≤ v ^ 3 * (5 / 8 + 15 * v / 64 + 9 * v ^ 2 / 64) := by positivity
    linarith
  have f : low v = (1 - 2 * v) * (1 + v / 2 + 3 * v ^ 2 / 8) := by unfold low; ring
  rw [f, mul_assoc]
  exact mul_le_of_le_one_right (by linarith) a

/-- **The moments give `H`.** -/
theorem integral_low (t : ℝ) : (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * low ((1 - t) * cos θ ^ 2 / 2)) = π / 4 * H t := by
  obtain ⟨m0, m2, m4, m6, m8⟩ := moments
  have i : ∀ (c : ℝ) (n : ℕ), IntervalIntegrable (fun θ => c * cos θ ^ n) volume 0 (π / 2) := fun c n => (by fun_prop : Continuous fun θ => c * cos θ ^ n).intervalIntegrable _ _
  have e : ∀ θ, sin θ ^ 2 * low ((1 - t) * cos θ ^ 2 / 2) = 1 * cos θ ^ 0 + (-1 - 3 * (1 - t) / 4) * cos θ ^ 2 + (3 * (1 - t) / 4 - 5 * (1 - t) ^ 2 / 32) * cos θ ^ 4 +
      (5 * (1 - t) ^ 2 / 32 - 3 * (1 - t) ^ 3 / 32) * cos θ ^ 6 + 3 * (1 - t) ^ 3 / 32 * cos θ ^ 8 := fun θ => by
    rw [Real.sin_sq]; unfold low; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((((i _ 0).add (i _ 2)).add (i _ 4)).add (i _ 6)) (i _ 8), intervalIntegral.integral_add (((i _ 0).add (i _ 2)).add (i _ 4)) (i _ 6),
    intervalIntegral.integral_add ((i _ 0).add (i _ 2)) (i _ 4), intervalIntegral.integral_add (i _ 0) (i _ 2)]
  simp only [intervalIntegral.integral_const_mul]
  rw [m0, m2, m4, m6, m8]; unfold H; ring
end CapThrough
