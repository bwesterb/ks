import Turns.Matrix

/-! # Sharpness of the matrix inequality, and the least coefficient `c*` -/

open Matrix

namespace Turns

/-- The reflection `1 - 2vvᵀ` with `v = (√((1-t)/2), √((1-t)/2), √t)`. -/
noncomputable def refl (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t, t - 1, -√(2 * t * (1 - t)); t - 1, t, -√(2 * t * (1 - t));
    -√(2 * t * (1 - t)), -√(2 * t * (1 - t)), 1 - 2 * t]

theorem refl_orth {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Orth (refl t) := by
  have hz : √(2 * t * (1 - t)) ^ 2 = 2 * t * (1 - t) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  rw [Orth, mem_orthogonalGroup_iff]
  unfold refl
  generalize √(2 * t * (1 - t)) = z at hz ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> nlinarith

theorem refl_L (c : ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : 12 * t ^ 2 ≤ 1) :
    L c (refl t) 0 0 = 2 * t ^ 2 + 2 * c * ((1 - 3 * t) / (1 + t)) ^ 2 ∧
    L c (refl t) 1 1 = 2 * t ^ 2 + 2 * c * ((1 - 3 * t) / (1 + t)) ^ 2 := by
  have ht : t < 1 / 3 := by nlinarith
  have hz : √(2 * t * (1 - t)) ^ 2 = 2 * t * (1 - t) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have e : ∀ z : ℝ, z ^ 2 = 2 * t * (1 - t) →
      (|(t - 1) ^ 2 - z ^ 2| / (1 - t ^ 2)) ^ 2 = ((1 - 3 * t) / (1 + t)) ^ 2 := by
    intro z h
    have h2 : (1 - t) ≠ 0 := by linarith
    have h3 : (1 + t) ≠ 0 := by linarith
    rw [div_pow, sq_abs, h, ← div_pow]; congr 1
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]; field_simp; ring
  have e' : ∀ z : ℝ, z ^ 2 = 2 * t * (1 - t) →
      (|z ^ 2 - (t - 1) ^ 2| / (1 - t ^ 2)) ^ 2 = ((1 - 3 * t) / (1 + t)) ^ 2 := by
    intro z h; rw [← e z h, abs_sub_comm]
  constructor <;> simp only [L, rowImb, colImb] <;>
    simp [refl] <;> [rw [e _ hz]; rw [e' _ hz]] <;> ring

/-- Fact 1 for `c` implies the condition on `c`. -/
theorem admissible_of_factOne {c : ℝ} (h : FactOne c) : Admissible c := by
  intro t h0 h1
  have ht : t < 1 / 3 := by nlinarith
  have := h _ (refl_orth h0 (by linarith))
  obtain ⟨e0, e1⟩ := refl_L c h0 h1
  simp only [Fin.sum_univ_three] at this
  have a0 := le_max_right 0 (1 / 3 - L c (refl t) 0 0)
  have a1 := le_max_right 0 (1 / 3 - L c (refl t) 1 1)
  have m := fun i j => le_max_left 0 (1 / 3 - L c (refl t) i j)
  have key : 1 / 3 ≤ L c (refl t) 0 0 + L c (refl t) 1 1 := by
    linarith [m 0 1, m 0 2, m 1 0, m 1 2, m 2 0, m 2 1, m 2 2]
  rw [e0, e1, div_pow] at key
  have hp : 0 < (1 + t) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right key hp.le
  have e : (2 * t ^ 2 + 2 * c * ((1 - 3 * t) ^ 2 / (1 + t) ^ 2) +
      (2 * t ^ 2 + 2 * c * ((1 - 3 * t) ^ 2 / (1 + t) ^ 2))) * (1 + t) ^ 2 =
      4 * t ^ 2 * (1 + t) ^ 2 + 4 * c * (1 - 3 * t) ^ 2 := by field_simp; ring
  rw [e] at this
  linarith

/-- The matrix with diagonal `-1/3` and `2/3` elsewhere. -/
noncomputable def third : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1/3, 2/3, 2/3; 2/3, -1/3, 2/3; 2/3, 2/3, -1/3]

theorem third_orth : Orth third := by
  rw [Orth, mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [third, mul_apply, Fin.sum_univ_three]

theorem third_L (c : ℝ) (i : Fin 3) : L c third i i = 2 / 9 := by
  fin_cases i <;> norm_num [L, rowImb, colImb, third]

theorem third_sum (c κ : ℝ) : 3 * κ - 2 / 3 ≤ ∑ i, ∑ j, max 0 (κ - L c third i j) := by
  have row : ∀ i, κ - 2 / 9 ≤ ∑ j, max 0 (κ - L c third i j) := by
    intro i
    rw [← third_L c i]
    exact (le_max_right _ _).trans (Finset.single_le_sum
      (f := fun j => max 0 (κ - L c third i j)) (fun _ _ => le_max_left _ _) (Finset.mem_univ i))
  have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => row i
  simp at this ⊢
  linarith

/-! ### The least coefficient -/

theorem cubic_root : ∃ r : ℝ, 0 < r ∧ 12 * r ^ 2 < 1 ∧ 1 - 3 * r - 6 * r ^ 2 + 9 * r ^ 3 = 0 := by
  have hc : ContinuousOn (fun r : ℝ => 1 - 3 * r - 6 * r ^ 2 + 9 * r ^ 3) (Set.Icc (1 / 4) (13 / 50)) := by
    fun_prop
  obtain ⟨r, ⟨h1, h2⟩, h⟩ := intermediate_value_Icc' (by norm_num) hc
    (show (0:ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num)
  exact ⟨r, by linarith, by nlinarith, h⟩

theorem cubic_unique {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hr1 : 12 * r ^ 2 ≤ 1) (hs1 : 12 * s ^ 2 ≤ 1)
    (h : 1 - 3 * r - 6 * r ^ 2 + 9 * r ^ 3 = 0) (h' : 1 - 3 * s - 6 * s ^ 2 + 9 * s ^ 3 = 0) : r = s := by
  have e : (r - s) * (3 + 6 * (r + s) - 9 * (r ^ 2 + r * s + s ^ 2)) = 0 := by
    linear_combination h' - h
  rcases mul_eq_zero.1 e with e | e
  · linarith
  · nlinarith [sq_nonneg (r - s)]

/-- The value at the root is the least coefficient. -/
theorem least_at_root {r : ℝ} (h0 : 0 ≤ r) (h1 : 12 * r ^ 2 ≤ 1)
    (h : 1 - 3 * r - 6 * r ^ 2 + 9 * r ^ 3 = 0) :
    IsLeast {c | Admissible c} ((1 / 12 - r ^ 2) * (1 + r) ^ 2 / (1 - 3 * r) ^ 2) := by
  have hr : r < 1 / 3 := by nlinarith
  have hK : 0 < (1 - 3 * r) ^ 2 := by have : 0 < 1 - 3 * r := by linarith
                                      positivity
  constructor
  · intro t ht0 ht1
    obtain ⟨c, hc⟩ : ∃ c, c = (1 / 12 - r ^ 2) * (1 + r) ^ 2 / (1 - 3 * r) ^ 2 := ⟨_, rfl⟩
    rw [← hc]
    have hcK : c * (1 - 3 * r) ^ 2 = (1 / 12 - r ^ 2) * (1 + r) ^ 2 := by
      rw [hc, div_mul_cancel₀ _ hK.ne']
    have c0 : 0 ≤ c := by rw [hc]; apply div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hK.le
    have e1 : -(6 * c + 1 / 6) = r ^ 2 * (2 + 2 * r) - 2 * r * (9 * c + 11 / 12 + 2 * r * (2 + 2 * r) - r ^ 2) := by
      apply mul_right_cancel₀ hK.ne'
      linear_combination (-6 + 18 * r) * hcK + ((-2/3) * r ^ 0 + (4/3) * r ^ 1 + (2) * r ^ 2) * h
    have e2 : c - 1 / 12 = r ^ 2 * (9 * c + 11 / 12 + 2 * r * (2 + 2 * r) - r ^ 2) := by
      apply mul_right_cancel₀ hK.ne'
      linear_combination (1 - 9 * r ^ 2) * hcK + ((0) * r ^ 0 + (2/3) * r ^ 1 + (-4/3) * r ^ 2 + (-2) * r ^ 3) * h
    have q : 0 ≤ t ^ 2 + (2 + 2 * r) * t + (9 * c + 11 / 12 + 2 * r * (2 + 2 * r) - r ^ 2) := by
      have : 0 ≤ (2 + 2 * r) * t := by positivity
      nlinarith [sq_nonneg t]
    have := mul_nonneg (sq_nonneg (t - r)) q
    linear_combination this - t * e1 - e2
  · intro c hc
    rw [div_le_iff₀ hK]
    exact hc r h0 h1

theorem admissible_up : Admissible (522414 / 1000000) := by
  intro t h0 h1
  have := mul_nonneg (sq_nonneg (t - 253626 / 1000000)) (by positivity : 0 ≤ t ^ 2 + 25 / 10 * t + 6)
  nlinarith [sq_nonneg (t - 253626 / 1000000)]

theorem admissible_low {c : ℝ} (h : Admissible c) : 522413 / 1000000 < c := by
  have := h (253626 / 1000000) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

end Turns
