import ThirtyFiveContacts.Statement
import Mathlib.NumberTheory.Niven

/-!
# Why six: the algebra of 063 (`063-sixfold-longitude.md`)

Only the algebra: `cos ω`, `λ`, the coefficient `C_m`, `C₆ < 0`, the equal steps of longitude, the mean over the spin, the irrationality of
`ω/π`.  The localisation (that the best probability changes by `C_m ε² + o(ε²)`) is NOT proved here.
-/

open MeasureTheory
open scoped Matrix

namespace ThirtyFiveContacts.Six

/-- `τ = 1/√(2 + (√2-1)²)`, the common height at the double tie. -/
noncomputable def τ : ℝ := 1 / √(2 + (√2 - 1) ^ 2)
/-- `ω`, the step of longitude: `cos ω = -τ²/(1-τ²)`. -/
noncomputable def ω : ℝ := Real.arccos (-τ ^ 2 / (1 - τ ^ 2))
/-- `λ = -cos 2ω`. -/
noncomputable def lam : ℝ := -Real.cos (2 * ω)
/-- **The coefficient of 063.** -/
noncomputable def C (m : ℕ) : ℝ := (1 - Real.cos (m * ω)) * (Real.cos (2 * ω) - Real.cos (2 * m * ω)) / (Real.pi * √(1 - lam ^ 2))

lemma q2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
lemma q_gt : (1.41421356 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
lemma q_lt : √2 < (1.41421357 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

lemma τ_sq : τ ^ 2 = 1 / (5 - 2 * √2) := by
  have := q_lt
  unfold τ; rw [div_pow, Real.sq_sqrt (by positivity)]; congr 1 <;> nlinarith [q2]

/-- `cos ω = -τ²/(1-τ²) = -(2+√2)/4`. -/
theorem cos_ω : Real.cos ω = -(2 + √2) / 4 ∧ -τ ^ 2 / (1 - τ ^ 2) = -(2 + √2) / 4 := by
  have a := q_lt; have b := q_gt
  have e : -τ ^ 2 / (1 - τ ^ 2) = -(2 + √2) / 4 := by
    have h1 : (5 - 2 * √2) ≠ 0 := by linarith
    have h2 : (4 - 2 * √2) ≠ 0 := by linarith
    rw [τ_sq, show -(1 / (5 - 2 * √2)) / (1 - 1 / (5 - 2 * √2)) = -1 / (4 - 2 * √2) by
      rw [show 1 - 1 / (5 - 2 * √2) = (4 - 2 * √2) / (5 - 2 * √2) by field_simp; ring]; field_simp, div_eq_div_iff h2 (by norm_num)]
    linear_combination -2 * q2
  exact ⟨by unfold ω; rw [e, Real.cos_arccos (by linarith) (by linarith)], e⟩

/-- `λ = 1/4 - 1/√2`. -/
theorem lam_eq : lam = 1 / 4 - √2 / 2 := by
  unfold lam; rw [Real.cos_two_mul, cos_ω.1]; linear_combination -q2 / 8

lemma cos_two : Real.cos (2 * ω) = √2 / 2 - 1 / 4 := by have := lam_eq; unfold lam at this; linarith

/-- `cos 6ω` in closed form. -/
lemma cos_six : Real.cos (6 * ω) = 4 * (√2 / 2 - 1 / 4) ^ 3 - 3 * (√2 / 2 - 1 / 4) := by
  rw [show 6 * ω = 3 * (2 * ω) by ring, Real.cos_three_mul, cos_two]

/-- **The numbers of the text**: `-0.990 < cos 6ω < -0.989`, `cos 12ω > 0.95 > cos 2ω`. -/
theorem cos_numbers : -0.990 < Real.cos (6 * ω) ∧ Real.cos (6 * ω) < -0.989 ∧ 0.95 < Real.cos (12 * ω) ∧ Real.cos (2 * ω) < 0.95 := by
  have a := q_lt; have b := q_gt
  have e : Real.cos (6 * ω) = -(13 + 2 * √2) / 16 := by
    rw [cos_six]; ring_nf
    have c2 : √2 ^ 2 = 2 := by rw [pow_two]; exact q2
    have c3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, c2]
    rw [c2, c3]; ring
  have h12 : Real.cos (12 * ω) = 2 * Real.cos (6 * ω) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  have l : Real.cos (6 * ω) < -0.989 := by rw [e]; linarith
  refine ⟨by rw [e]; linarith, l, ?_, by rw [cos_two]; linarith⟩
  rw [h12]; nlinarith

lemma root_pos : 0 < √(1 - lam ^ 2) := by
  have a := q_lt; have b := q_gt
  refine Real.sqrt_pos.2 ?_; rw [lam_eq]; nlinarith [q2]

/-- **`C₆ < 0`.** -/
theorem C_six_neg : C 6 < 0 := by
  obtain ⟨-, h2, h3, h4⟩ := cos_numbers
  unfold C
  refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ?_ ?_) (mul_pos Real.pi_pos root_pos)
  · push_cast; linarith
  · push_cast; rw [show 2 * 6 * ω = 12 * ω by ring]; linarith

/-- **No harmonic does better** than `-2 (1 - cos 2ω) / (π √(1-λ²))`. -/
theorem C_ge (m : ℕ) : -2 * (1 - Real.cos (2 * ω)) / (Real.pi * √(1 - lam ^ 2)) ≤ C m := by
  unfold C
  refine div_le_div_of_nonneg_right ?_ (mul_pos Real.pi_pos root_pos).le
  have a1 := Real.cos_le_one (m * ω); have a2 := Real.neg_one_le_cos (m * ω)
  have b1 := Real.cos_le_one (2 * m * ω); have b2 := Real.cos_le_one (2 * ω)
  nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1), mul_nonneg (sub_nonneg.2 b2) (by linarith : 0 ≤ 1 + Real.cos (m * ω))]

/-- **`ω/π` is irrational.** -/
theorem irrational : Irrational (ω / Real.pi) := by
  rintro ⟨q, hq⟩
  have h := Real.isIntegral_two_mul_cos_rat_mul_pi q
  rw [hq, div_mul_cancel₀ _ Real.pi_ne_zero, cos_ω.1] at h
  have h1 : IsIntegral ℤ ((2 * (-(2 + √2) / 4) + 1) ^ 2 : ℝ) := (h.add isIntegral_one).pow 2
  rw [show (2 * (-(2 + √2) / 4) + 1) ^ 2 = ((1 / 2 : ℚ) : ℝ) by push_cast; linear_combination q2 / 4] at h1
  have h2 : IsIntegral ℤ (1 / 2 : ℚ) := isIntegral_algebraMap_iff.1 h1
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  have : (2 * n : ℚ) = 1 := by have : (n:ℚ) = 1 / 2 := hn; rw [this]; norm_num
  have : 2 * n = 1 := by exact_mod_cast this
  omega

/-! ### The steps of longitude never reverse -/

/-- The four rays `a, x, y, c` at the double tie, and the pole `p* = τ (1, 1, √2-1)`. -/
noncomputable def ray : Fin 4 → Fin 3 → ℝ := ![![0, √2 / 2, √2 / 2], ![1, 0, 0], ![0, 1, 0], ![√2 / 2, 0, √2 / 2]]
noncomputable def pole : Fin 3 → ℝ := ![τ, τ, τ * (√2 - 1)]

/-- **The four rays are equally spaced in longitude, all steps in the same direction**: unit pole, unit rays, all at height `τ`; for each of
the three steps the parts orthogonal to the pole have inner product `-τ²` (so the cosine of the step is `-τ²/(1-τ²)`), and the oriented
volume with the pole, which has the sign of the step, is the same positive number. -/
theorem steps : pole ⬝ᵥ pole = 1 ∧ (∀ i, ray i ⬝ᵥ ray i = 1 ∧ pole ⬝ᵥ ray i = τ) ∧
    ∀ i : Fin 3, (ray i.castSucc - τ • pole) ⬝ᵥ (ray i.succ - τ • pole) = -τ ^ 2 ∧
      pole ⬝ᵥ (ray i.castSucc ⨯₃ ray i.succ) = τ * (√2 - 1) ∧ 0 < τ * (√2 - 1) := by
  have a := q_lt; have b := q_gt
  have t0 : 0 < τ := by unfold τ; positivity
  have t : τ * τ * (5 - 2 * √2) = 1 := by rw [← pow_two, τ_sq]; exact div_mul_cancel₀ _ (by linarith)
  have p : pole ⬝ᵥ pole = 1 := by
    simp only [pole, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; linear_combination t + τ * τ * q2
  have r : ∀ i, ray i ⬝ᵥ ray i = 1 ∧ pole ⬝ᵥ ray i = τ := by
    intro i; fin_cases i <;> constructor <;> simp [pole, ray, dotProduct, Fin.sum_univ_three] <;>
      first | linear_combination q2 / 2 | linear_combination τ * q2 / 2
  refine ⟨p, r, fun i => ⟨?_, ?_, mul_pos t0 (by linarith)⟩⟩
  · have o : ray i.castSucc ⬝ᵥ ray i.succ = 0 := by fin_cases i <;> simp [ray, dotProduct, Fin.sum_univ_three]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, o, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, p,
      dotProduct_comm _ pole, (r _).2, (r _).2]
    simp only [smul_eq_mul]; ring
  · fin_cases i <;> simp [pole, ray, crossProduct, dotProduct, Fin.sum_univ_three] <;> linear_combination -τ * q2 / 2

/-! ### The mean over the common spin -/

/-- The mean over one turn. -/
noncomputable def mean (f : ℝ → ℝ) : ℝ := (∫ θ in (0:ℝ)..(2 * Real.pi), f θ) / (2 * Real.pi)

lemma mean_cos {m : ℕ} (hm : m ≠ 0) (b : ℝ) : ∫ θ in (0:ℝ)..(2 * Real.pi), Real.cos (2 * m * θ + b) = 0 := by
  have h : (2 * m : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_add (fun u => Real.cos u) h, integral_cos,
    show 2 * m * (2 * Real.pi) + b = b + ((2 * m : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.sin_add_nat_mul_two_pi]
  simp

lemma mean_prod {m : ℕ} (hm : m ≠ 0) (a b : ℝ) :
    ∫ θ in (0:ℝ)..(2 * Real.pi), Real.cos (m * (θ + a)) * Real.cos (m * (θ + b)) = Real.pi * Real.cos (m * (a - b)) := by
  have e : ∀ θ : ℝ, Real.cos (m * (θ + a)) * Real.cos (m * (θ + b)) = (Real.cos (2 * m * θ + m * (a + b)) + Real.cos (m * (a - b))) / 2 := by
    intro θ
    rw [show 2 * m * θ + m * (a + b) = m * (θ + a) + m * (θ + b) by ring, show m * (a - b) = m * (θ + a) - m * (θ + b) by ring,
      Real.cos_add, Real.cos_sub]; ring
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) (by simp),
    mean_cos hm, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **The mean of 063**: with longitudes `θ, θ+w, θ+2w, θ+3w` of `a, x, y, c`, `A = cos mφ_x - cos mφ_a`, `B = cos mφ_y - cos mφ_c`:
`E[A²] = E[B²] = 1 - cos mw`, `E[AB] = -cos 2mw · E[A²]`, and `E[AB - λ(A²+B²)/2] = (1 - cos mw)(-λ - cos 2mw)`. -/
theorem mean_spin {m : ℕ} (hm : m ≠ 0) (w l : ℝ) :
    let A : ℝ → ℝ := fun θ => Real.cos (m * (θ + w)) - Real.cos (m * (θ + 0))
    let B : ℝ → ℝ := fun θ => Real.cos (m * (θ + 2 * w)) - Real.cos (m * (θ + 3 * w))
    mean (fun θ => A θ * A θ) = 1 - Real.cos (m * w) ∧ mean (fun θ => B θ * B θ) = 1 - Real.cos (m * w) ∧
    mean (fun θ => A θ * B θ) = -Real.cos (2 * m * w) * (1 - Real.cos (m * w)) ∧
    mean (fun θ => A θ * B θ - l * (A θ * A θ + B θ * B θ) / 2) = (1 - Real.cos (m * w)) * (-l - Real.cos (2 * m * w)) := by
  intro A B
  have hπ := Real.pi_pos
  have four : ∀ a b c d : ℝ, ∫ θ in (0:ℝ)..(2 * Real.pi), (Real.cos (m * (θ + a)) - Real.cos (m * (θ + b))) * (Real.cos (m * (θ + c)) - Real.cos (m * (θ + d))) =
      Real.pi * (Real.cos (m * (a - c)) - Real.cos (m * (a - d)) - Real.cos (m * (b - c)) + Real.cos (m * (b - d))) := by
    intro a b c d
    have I : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ => Real.cos (m * (θ + a)) * Real.cos (m * (θ + b))) volume 0 (2 * Real.pi) := fun a b =>
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have e : ∀ θ : ℝ, (Real.cos (m * (θ + a)) - Real.cos (m * (θ + b))) * (Real.cos (m * (θ + c)) - Real.cos (m * (θ + d))) =
      Real.cos (m * (θ + a)) * Real.cos (m * (θ + c)) - Real.cos (m * (θ + a)) * Real.cos (m * (θ + d)) -
        Real.cos (m * (θ + b)) * Real.cos (m * (θ + c)) + Real.cos (m * (θ + b)) * Real.cos (m * (θ + d)) := fun θ => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (((I _ _).sub (I _ _)).sub (I _ _)) (I _ _), intervalIntegral.integral_sub ((I _ _).sub (I _ _)) (I _ _),
      intervalIntegral.integral_sub (I _ _) (I _ _), mean_prod hm, mean_prod hm, mean_prod hm, mean_prod hm]; ring
  have neg : ∀ u : ℝ, Real.cos (m * -u) = Real.cos (m * u) := fun u => by rw [mul_neg, Real.cos_neg]
  have AA : ∫ θ in (0:ℝ)..(2 * Real.pi), A θ * A θ = 2 * Real.pi * (1 - Real.cos (m * w)) := by
    rw [four]; simp only [sub_self, sub_zero, zero_sub, neg, mul_zero, Real.cos_zero]; ring
  have BB : ∫ θ in (0:ℝ)..(2 * Real.pi), B θ * B θ = 2 * Real.pi * (1 - Real.cos (m * w)) := by
    rw [four, show 2 * w - 3 * w = -w by ring, show 3 * w - 2 * w = w by ring]
    simp only [sub_self, neg, mul_zero, Real.cos_zero]; ring
  have AB : ∫ θ in (0:ℝ)..(2 * Real.pi), A θ * B θ = 2 * Real.pi * (-Real.cos (2 * m * w) * (1 - Real.cos (m * w))) := by
    rw [four, show w - 2 * w = -w by ring, show w - 3 * w = -(2 * w) by ring, zero_sub, zero_sub]
    simp only [neg]
    have t : Real.cos (m * (3 * w)) + Real.cos (m * w) = 2 * Real.cos (m * (2 * w)) * Real.cos (m * w) := by
      rw [show m * (3 * w) = m * (2 * w) + m * w by ring, Real.cos_add]
      have : Real.cos (m * w) = Real.cos (m * (2 * w) - m * w) := by congr 1; ring
      rw [Real.cos_sub] at this; linear_combination this
    rw [show 2 * m * w = m * (2 * w) by ring]; linear_combination Real.pi * t
  have cA : Continuous A := by fun_prop
  have cB : Continuous B := by fun_prop
  have tw : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨by unfold mean; rw [AA]; field_simp, by unfold mean; rw [BB]; field_simp, by unfold mean; rw [AB]; field_simp, ?_⟩
  unfold mean
  have e : ∀ θ, A θ * B θ - l * (A θ * A θ + B θ * B θ) / 2 = A θ * B θ - l / 2 * (A θ * A θ + B θ * B θ) := fun θ => by ring
  simp only [e]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), AA, BB, AB]
  field_simp; ring

/-- `C_m` is the mean of 063 at `w = ω`, `l = λ`, divided by the density `π √(1-λ²)`. -/
theorem C_eq_mean {m : ℕ} (hm : m ≠ 0) : C m = mean (fun θ =>
    (Real.cos (m * (θ + ω)) - Real.cos (m * (θ + 0))) * (Real.cos (m * (θ + 2 * ω)) - Real.cos (m * (θ + 3 * ω))) -
      lam * ((Real.cos (m * (θ + ω)) - Real.cos (m * (θ + 0))) * (Real.cos (m * (θ + ω)) - Real.cos (m * (θ + 0))) +
        (Real.cos (m * (θ + 2 * ω)) - Real.cos (m * (θ + 3 * ω))) * (Real.cos (m * (θ + 2 * ω)) - Real.cos (m * (θ + 3 * ω)))) / 2) /
    (Real.pi * √(1 - lam ^ 2)) := by
  have h := (mean_spin hm ω lam).2.2.2
  simp only at h
  rw [h]; unfold C; congr 2; unfold lam; ring

end ThirtyFiveContacts.Six
