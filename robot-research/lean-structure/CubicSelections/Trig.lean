import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-! # The inequality for the extra coordinate: `sin` lies below its tangent lines -/

open Real

namespace CubicSelections

theorem sin_lt_tangent {φ y : ℝ} (h0 : 0 < φ) (h1 : φ < π) (y0 : 0 ≤ y) (y1 : y ≤ π) (h : y ≠ φ) :
    sin y < sin φ + cos φ * (y - φ) := by
  have d := hasDerivAt_sin φ
  have mφ : φ ∈ Set.Icc 0 π := ⟨h0.le, h1.le⟩
  have my : y ∈ Set.Icc 0 π := ⟨y0, y1⟩
  rcases lt_or_gt_of_ne h with l | l
  · have := strictConcaveOn_sin_Icc.lt_slope_of_hasDerivAt my mφ l d
    rw [slope_def_field, lt_div_iff₀ (by linarith)] at this
    linarith
  · have := strictConcaveOn_sin_Icc.slope_lt_of_hasDerivAt mφ my l d
    rw [slope_def_field, div_lt_iff₀ (by linarith)] at this
    linarith

/-- The logarithmic form, with equality only at the point of contact. -/
theorem log_sin_le {φ σ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (y0 : 0 ≤ φ + σ) (y1 : φ + σ ≤ π) (hs : 0 < sin (φ + σ)) :
    log (sin (φ + σ) / sin φ) ≤ cos φ / sin φ * σ ∧
      (log (sin (φ + σ) / sin φ) = cos φ / sin φ * σ → σ = 0) := by
  have s0 := sin_pos_of_pos_of_lt_pi h0 h1
  have l := log_le_sub_one_of_pos (div_pos hs s0)
  have key : σ ≠ 0 → sin (φ + σ) / sin φ - 1 < cos φ / sin φ * σ := by
    intro hσ
    have := sin_lt_tangent h0 h1 y0 y1 (fun e => hσ (by linarith))
    rw [sub_lt_iff_lt_add, div_lt_iff₀ s0]
    have e : (cos φ / sin φ * σ + 1) * sin φ = sin φ + cos φ * (φ + σ - φ) := by field_simp; ring
    rw [e]; exact this
  constructor
  · by_cases hσ : σ = 0
    · subst hσ; simp [s0.ne']
    · exact l.trans (key hσ).le
  · intro e
    by_contra hσ
    linarith [key hσ]

/-- `b b' - t u` in the angles. -/
theorem sin_product (φ η ζ : ℝ) :
    sin (φ + η) * sin (φ + ζ) - sin η * sin ζ = sin φ * sin (φ + (η + ζ)) := by
  have h := sin_sq_add_cos_sq φ
  simp only [sin_add, cos_add]
  linear_combination (sin η * sin ζ) * h

theorem two_sums (φ η : ℝ) :
    sin (φ + η) * sin (φ - η) = sin φ ^ 2 - sin η ^ 2 ∧ sin (φ + η) - 2 * cos φ * sin η = sin (φ - η) := by
  have h := sin_sq_add_cos_sq φ
  have k := sin_sq_add_cos_sq η
  constructor
  · simp only [sin_add, sin_sub]
    linear_combination sin φ ^ 2 * k - sin η ^ 2 * h
  · simp only [sin_add, sin_sub]; ring

/-- The sum of the two angles stays in one arch of the sine. -/
theorem range_of_angles {φ η ζ : ℝ} (h0 : 0 < φ) (h1 : φ < π) (a0 : -π < η) (a1 : η < π) (b0 : -π < ζ) (b1 : ζ < π)
    (hs : 0 < sin (φ + (η + ζ))) (h : 0 < sin (φ + η) ∨ 0 < sin (φ + ζ) ∨ sin η * sin ζ < 0) :
    0 ≤ φ + (η + ζ) ∧ φ + (η + ζ) ≤ π := by
  have pp := pi_pos
  -- angles with positive `sin (φ + η)`
  have win : ∀ x : ℝ, -π < x → x < π → 0 < sin (φ + x) → 0 < φ + x ∧ φ + x < π := by
    intro x x0 x1 hx
    constructor
    · by_contra hn
      push Not at hn
      have := sin_nonneg_of_nonneg_of_le_pi (x := -(φ + x)) (by linarith) (by linarith)
      rw [sin_neg] at this; linarith
    · by_contra hn
      push Not at hn
      have := sin_nonneg_of_nonneg_of_le_pi (x := φ + x - π) (by linarith) (by linarith)
      rw [sin_sub_pi] at this; linarith
  have tot : -π < φ + (η + ζ) ∧ φ + (η + ζ) < 2 * π := by
    rcases h with h | h | h
    · have := win η a0 a1 h; constructor <;> linarith
    · have := win ζ b0 b1 h; constructor <;> linarith
    · rcases mul_neg_iff.1 h with ⟨h, h'⟩ | ⟨h, h'⟩
      · have q : ζ < 0 := by
          by_contra hn; linarith [sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hn) b1.le]
        have q' : 0 < η := by
          by_contra hn; linarith [sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hn) a0.le]
        constructor <;> linarith
      · have q : η < 0 := by
          by_contra hn; linarith [sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hn) a1.le]
        have q' : 0 < ζ := by
          by_contra hn; linarith [sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hn) b0.le]
        constructor <;> linarith
  constructor
  · by_contra hn
    push Not at hn
    linarith [sin_nonpos_of_nonpos_of_neg_pi_le hn.le tot.1.le]
  · by_contra hn
    push Not at hn
    have := sin_nonneg_of_nonneg_of_le_pi (x := φ + (η + ζ) - π) (by linarith) (by linarith)
    rw [sin_sub_pi] at this; linarith

/-- Polar coordinates adapted to the form `b² - 2 cos φ b t + t²`, off the cut `t = 0, b ≤ 0`. -/
theorem polar {φ b t : ℝ} (h0 : 0 < φ) (h1 : φ < π) (h : t = 0 → 0 < b) :
    ∃ r η : ℝ, 0 < r ∧ -π < η ∧ η < π ∧ r * b = sin (φ + η) ∧ r * t = sin η := by
  have s0 := sin_pos_of_pos_of_lt_pi h0 h1
  set z : ℂ := ⟨b - cos φ * t, sin φ * t⟩ with hz
  have z0 : z ≠ 0 := by
    intro e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [hz, Complex.zero_re, Complex.zero_im] at e1 e2
    have t0 := (mul_eq_zero.1 e2).resolve_left s0.ne'
    have := h t0
    rw [t0] at e1; linarith
  have n0 : 0 < ‖z‖ := norm_pos_iff.2 z0
  have c1 : ‖z‖ * cos z.arg = b - cos φ * t := by rw [Complex.norm_mul_cos_arg]
  have c2 : ‖z‖ * sin z.arg = sin φ * t := by rw [Complex.norm_mul_sin_arg]
  refine ⟨sin φ / ‖z‖, z.arg, div_pos s0 n0, Complex.neg_pi_lt_arg z, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne (Complex.arg_le_pi z) fun e => ?_
    have := Complex.arg_eq_pi_iff.1 e
    simp only [hz] at this
    have t0 := (mul_eq_zero.1 this.2).resolve_left s0.ne'
    have q := h t0
    rw [t0] at this; linarith [this.1]
  · rw [sin_add, div_mul_eq_mul_div, div_eq_iff n0.ne']
    linear_combination -(sin φ) * c1 - cos φ * c2
  · rw [div_mul_eq_mul_div, div_eq_iff n0.ne']
    linear_combination -c2

end CubicSelections
