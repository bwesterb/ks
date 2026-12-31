import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rings of five: the numbers (math-model 060c, section 2)

`x i` is the squared cosine of the angle between the two neighbours of the ray `i` on a ring of five rays; the five
numbers satisfy `IsFive` (`Pentagon.lean`).  The loss is `2 - ∑ x i`, the turning `∑ arcsin √(x i)`. -/

open Real

namespace HalfTurn

/-- The relation between the five squared cosines. -/
def IsFive (x : Fin 5 → ℝ) : Prop := ∀ i, x i = (1 - x (i + 2)) * (1 - x (i + 3))

/-- `(√5 - 1) / 2`. -/
noncomputable def φ : ℝ := (√5 - 1) / 2

theorem φ_sq : φ ^ 2 = 1 - φ := by
  have : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  unfold φ; linear_combination this / 4

theorem φ_bounds : 0.618033 < φ ∧ φ < 0.618034 := by
  unfold φ
  have h1 : (2.236067 : ℝ) < √5 := lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √5 < (2.236068 : ℝ) := (sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor <;> linarith

variable {x : Fin 5 → ℝ}

theorem IsFive.eqs (h : IsFive x) : x 0 = (1 - x 2) * (1 - x 3) ∧ x 1 = (1 - x 3) * (1 - x 4) ∧ x 2 = (1 - x 4) * (1 - x 0) ∧
    x 3 = (1 - x 0) * (1 - x 1) ∧ x 4 = (1 - x 1) * (1 - x 2) := ⟨h 0, h 1, h 2, h 3, h 4⟩

/-- Two next-but-one numbers have sum less than 1. -/
theorem IsFive.add_lt (h : IsFive x) (h0 : ∀ i, 0 < x i) (h1 : ∀ i, x i < 1) (i : Fin 5) : x i + x (i + 2) < 1 := by
  have := h i
  have a := h0 (i + 3)
  have b := h1 (i + 2)
  nlinarith

/-- If all are at most 1/2, all are at least 1/4. -/
theorem IsFive.quarter (h : IsFive x) (h2 : ∀ i, x i ≤ 1 / 2) (i : Fin 5) : 1 / 4 ≤ x i := by
  rw [h i]
  nlinarith [h2 (i + 2), h2 (i + 3)]

theorem IsFive.shift (h : IsFive x) (j : Fin 5) : IsFive fun i => x (i + j) := fun i => by
  show x (i + j) = (1 - x (i + 2 + j)) * (1 - x (i + 3 + j))
  rw [h (i + j), add_right_comm i j 2, add_right_comm i j 3]

theorem IsFive.reverse (h : IsFive x) : IsFive fun i => x (-i) := fun i => by
  show x (-i) = (1 - x (-(i + 2))) * (1 - x (-(i + 3)))
  have e : ∀ i : Fin 5, -(i + 2) = -i + 3 ∧ -(i + 3) = -i + 2 := by decide
  rw [h (-i), (e i).1, (e i).2, mul_comm]

/-! ### The loss -/

/-- **The loss is at most `2 - 5 (3 - √5) / 2`**, for every ring of five different rays; equality only if all five
numbers are equal. -/
theorem loss_le (h : IsFive x) (h0 : ∀ i, 0 < x i) (h1 : ∀ i, x i < 1) :
    2 - ∑ i, x i ≤ 2 - 5 * (3 - √5) / 2 ∧ (2 - ∑ i, x i = 2 - 5 * (3 - √5) / 2 → ∀ i, x i = (3 - √5) / 2) := by
  have key : ∀ x : Fin 5 → ℝ, IsFive x → (∀ i, 0 < x i) → (∀ i, x i < 1) →
      2 - ∑ i, x i ≤ 2 - 5 * (3 - √5) / 2 ∧ (2 - ∑ i, x i = 2 - 5 * (3 - √5) / 2 → x 0 = (3 - √5) / 2) := by
    intro x h h0 h1
    obtain ⟨e0, e1, e2, e3, e4⟩ := h.eqs
    have t0 := h0 0
    have t1 := h1 0
    have a0 := h1 2
    have b0 := h1 3
    have hφ : (3 - √5) / 2 = φ ^ 2 := by rw [φ_sq]; unfold φ; ring
    have hD : 2 - 5 * (3 - √5) / 2 = φ ^ 5 := by
      have : φ ^ 5 = 5 * φ - 3 := by linear_combination (φ ^ 3 - φ ^ 2 + 2 * φ - 3) * φ_sq
      rw [this]; unfold φ; ring
    obtain ⟨p1, p2⟩ := φ_bounds
    have p0 : 0 < φ := by linarith
    set s := √(x 0) with hs
    have s0 : 0 < s := sqrt_pos.2 t0
    have s2 : s ^ 2 = x 0 := sq_sqrt t0.le
    have s1 : s < 1 := by nlinarith
    have am : 2 * s ≤ (1 - x 2) + (1 - x 3) := by
      refine le_of_sq_le_sq ?_ (by linarith)
      nlinarith [sq_nonneg (x 2 - x 3)]
    have D1 : (2 - ∑ i, x i) * (1 - x 0) = x 0 * (1 + x 0 - (1 - x 2) - (1 - x 3)) := by
      rw [Fin.sum_univ_five]
      have k1 : x 1 * (1 - x 0) = (1 - x 3) * x 2 := by
        rw [e0]; linear_combination e1 - (1 - x 3) * e4
      have k4 : x 4 * (1 - x 0) = (1 - x 2) * x 3 := by
        rw [e0]; linear_combination e4 - (1 - x 2) * e1
      linear_combination -k1 - k4 + (-2) * e0
    have D2 : (2 - ∑ i, x i) * (1 + s) ≤ s ^ 2 * (1 - s) := by
      have : (2 - ∑ i, x i) * (1 + s) * (1 - s) ≤ s ^ 2 * (1 - s) * (1 - s) := by
        have e : (2 - ∑ i, x i) * (1 + s) * (1 - s) = (2 - ∑ i, x i) * (1 - x 0) := by rw [← s2]; ring
        rw [e, D1, ← s2]
        nlinarith [mul_le_mul_of_nonneg_left am (sq_nonneg s)]
      exact le_of_mul_le_mul_right this (by linarith)
    have cub : φ ^ 5 * (1 + s) - s ^ 2 * (1 - s) = (s - φ) ^ 2 * (s + φ ^ 3) := by
      have a : φ ^ 3 = 2 * φ - 1 := by linear_combination (φ - 1) * φ_sq
      have b : φ ^ 5 = 5 * φ - 3 := by linear_combination (φ ^ 3 - φ ^ 2 + 2 * φ - 3) * φ_sq
      rw [a, b]
      linear_combination (3 * s - 2 * φ + 3) * φ_sq
    rw [hD]
    have nn : 0 ≤ (s - φ) ^ 2 * (s + φ ^ 3) := by positivity
    constructor
    · have : (2 - ∑ i, x i) * (1 + s) ≤ φ ^ 5 * (1 + s) := by linarith
      exact le_of_mul_le_mul_right this (by linarith)
    · intro he
      rw [he] at D2
      have z : (s - φ) ^ 2 * (s + φ ^ 3) = 0 := le_antisymm (by linarith) nn
      rcases mul_eq_zero.1 z with z | z
      · rw [hφ, ← s2, show s = φ by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 z]]
      · have : 0 < s + φ ^ 3 := by positivity
        linarith
  refine ⟨(key x h h0 h1).1, fun he i => ?_⟩
  have s : ∑ l, x (l + i) = ∑ l, x l := Equiv.sum_comp (Equiv.addRight i) x
  have := (key _ (h.shift i) (fun l => h0 _) fun l => h1 _).2 (by rw [s]; exact he)
  simpa using this

/-- **The loss is at least 1/12** if all five numbers are at most 1/2. -/
theorem le_loss (h : IsFive x) (h2 : ∀ i, x i ≤ 1 / 2) : 1 / 12 ≤ 2 - ∑ i, x i := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := h.eqs
  have t2 := h2 0
  have t4 := h.quarter h2 0
  have k1 : x 1 * (1 - x 0) = (1 - x 3) * x 2 := by rw [e0]; linear_combination e1 - (1 - x 3) * e4
  have k4 : x 4 * (1 - x 0) = (1 - x 2) * x 3 := by rw [e0]; linear_combination e4 - (1 - x 2) * e1
  have D1 : (2 - ∑ i, x i) * (1 - x 0) = x 0 * (1 + x 0 - (1 - x 2) - (1 - x 3)) := by
    rw [Fin.sum_univ_five]; linear_combination -k1 - k4 + (-2) * e0
  have a2 := h2 2
  have b2 := h2 3
  -- (1 + t) / 2 bounds both `a` and `b`
  have ha : 2 * (1 - x 2) ≤ 1 + x 0 := by nlinarith [h2 4]
  have hb : 2 * (1 - x 3) ≤ 1 + x 0 := by nlinarith [h2 1]
  generalize 2 - ∑ i, x i = D at *
  generalize x 0 = t at *
  obtain ⟨a, ea⟩ : ∃ a, a = 1 - x 2 := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = 1 - x 3 := ⟨_, rfl⟩
  rw [← ea, ← eb] at e0 D1
  rw [← ea] at ha
  rw [← eb] at hb
  have a3 : 1 / 2 ≤ a := by linarith
  have b3 : 1 / 2 ≤ b := by linarith
  have goal : (1 - t) / 12 ≤ t * (1 + t - a - b) := by
    rcases le_total t (1 / 3) with h3 | h3
    · have s : a + b ≤ 2 * t + 1 / 2 := by nlinarith [mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 b3)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 3 * t) (by linarith : 0 ≤ 4 * t - 1), mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ t)]
    · have s : (a + b) * (1 + t) ≤ 2 * t + (1 + t) ^ 2 / 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]
      have : (1 - t) / 12 * (1 + t) ≤ t * (1 + t - a - b) * (1 + t) := by
        have q := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 3 * t - 1) (by linarith : 0 ≤ 1 - 2 * t)) (by linarith : 0 ≤ 1 - t)
        nlinarith [mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ t)]
      exact le_of_mul_le_mul_right this (by linarith)
  have : 1 / 12 * (1 - t) ≤ D * (1 - t) := by rw [D1]; linarith
  exact le_of_mul_le_mul_right this (by linarith)

end HalfTurn
