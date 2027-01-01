import EightyAngles.Degrees
import ManyInOneCap.Law

/-!
# The bound (1) of 077c: an average over all directions

READ THIS.  `delta_le`: if no open 45-degree cap contains ten of the thirty rays, then `δ ≤ (64/3)(30 c - 21)²`, `c = cos 45°` (so `30 c = 15 √2`), and this is below 97/100 (`delta_lt`).
The average: the integral over the unit ball, with the cap integral `ManyInOneCap.cap_leg` (degree 2).  Instead of the matrix `Q_p` the text averages, its product with `D` is averaged.
-/

open scoped InnerProductSpace
open Matrix MeasureTheory
open Classical
open TenBases (ballMeasure)
open StarBases (cap c45 Near)
open ManyInOneCap (J)

namespace EightyAngles

abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type} [Fintype V] {x : V → Fin 3 → ℝ}

/-- The ray as a vector of Euclidean space. -/
noncomputable def up (a : Fin 3 → ℝ) : E3 := WithLp.toLp 2 a

theorem inner_up (a b : Fin 3 → ℝ) : ⟪up a, up b⟫_ℝ = a ⬝ᵥ b := by
  simp [up, PiLp.inner_apply, dotProduct, Fin.sum_univ_three]; ring

theorem norm_up {a : Fin 3 → ℝ} (h : a ⬝ᵥ a = 1) : ‖up a‖ = 1 := by
  have := real_inner_self_eq_norm_sq (up a)
  rw [inner_up, h] at this
  nlinarith [norm_nonneg (up a)]

/-- Cauchy's inequality for the Frobenius product. -/
theorem frob_cs (A B : Matrix (Fin 3) (Fin 3) ℝ) : frob A B ^ 2 ≤ frob A A * frob B B := by
  have e : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, frob A B = ∑ p : Fin 3 × Fin 3, A p.1 p.2 * B p.1 p.2 := fun A B => by
    rw [Fintype.sum_prod_type]; simp [frob, Matrix.trace, Matrix.mul_apply]
  rw [e, e, e]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin 3 × Fin 3 => A p.1 p.2) fun p => B p.1 p.2
  simpa only [sq] using this

theorem frob_one_Dm (hu : UnitRays x) (hn : Fintype.card V = 30) : frob (Dm x) 1 = 0 := by
  unfold Dm S
  rw [frob_sub_left, frob_sum_left, Finset.sum_congr rfl fun v _ => (frob_P_one (x v)).trans (hu v), frob_smul_left, frob_one_one]
  simp [hn]; norm_num

theorem frob_Dm_P (a : Fin 3 → ℝ) : frob (Dm x) (P a) = ∑ v, (x v ⬝ᵥ a) ^ 2 - 10 * (a ⬝ᵥ a) := by
  unfold Dm S
  rw [frob_sub_left, frob_sum_left, Finset.sum_congr rfl fun v _ => frob_P_P _ _, frob_smul_left, frob_comm 1 (P a), frob_P_one]

/-- `(Σ (x·u)² - 10)² ≤ (2/3) δ` for a unit vector `u`. -/
theorem direction_le (hu : UnitRays x) (hn : Fintype.card V = 30) {u : Fin 3 → ℝ} (h : u ⬝ᵥ u = 1) : (∑ v, (x v ⬝ᵥ u) ^ 2 - 10) ^ 2 ≤ 2 / 3 * delta x := by
  have c := frob_cs (P u - (1 / 3 : ℝ) • 1) (Dm x)
  rw [frob_comm _ (Dm x), frob_sub_right, frob_smul_right, frob_one_Dm hu hn, frob_Dm_P, h, frob_sub_left, frob_sub_right, frob_sub_right, frob_smul_left, frob_smul_left, frob_smul_right, frob_smul_right, frob_comm 1 (P u), frob_P_one, frob_P_P, frob_one_one, h] at c
  unfold delta
  norm_num at c ⊢; linarith

theorem P_one (w : ℝ) : ManyInOneCap.P 1 w = (3 * w - 1) / 2 := by
  have : OverlapIslands.leg 1 = [-2, 6] := by decide +kernel
  unfold ManyInOneCap.P; rw [this]; simp; ring

theorem J_one : J 1 = 1 / 4 := by
  have : ManyInOneCap.prim (OverlapIslands.leg 1) = [-2, 2] := by decide +kernel
  unfold ManyInOneCap.J; rw [this]; simp; norm_num

/-- The sum of the second Legendre polynomials at a direction. -/
noncomputable def total (x : V → Fin 3 → ℝ) (q : E3) : ℝ := ∑ v, ManyInOneCap.P 1 (⟪up (x v), q⟫_ℝ ^ 2 / ‖q‖ ^ 2)

theorem total_sq_le (hu : UnitRays x) (hn : Fintype.card V = 30) {q : E3} (q0 : q ≠ 0) : total x q ^ 2 ≤ 3 / 2 * delta x := by
  have n0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 q0
  let u : Fin 3 → ℝ := WithLp.ofLp (‖q‖⁻¹ • q)
  have uq : up u = ‖q‖⁻¹ • q := rfl
  have u1 : u ⬝ᵥ u = 1 := by
    rw [← inner_up, uq, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have e : total x q = 3 / 2 * (∑ v, (x v ⬝ᵥ u) ^ 2 - 10) := by
    have : ∀ v, ManyInOneCap.P 1 (⟪up (x v), q⟫_ℝ ^ 2 / ‖q‖ ^ 2) = 3 / 2 * (x v ⬝ᵥ u) ^ 2 - 1 / 2 := fun v => by
      rw [P_one, ← inner_up, uq, real_inner_smul_right]; field_simp
    unfold total
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [hn]; ring
  rw [e]; nlinarith [direction_le hu hn u1]

theorem double_sum (hu : UnitRays x) (hn : Fintype.card V = 30) : ∑ v, ∑ w, ManyInOneCap.P 1 (⟪up (x w), up (x v)⟫_ℝ ^ 2) = 3 / 2 * delta x := by
  have h := frob_S_eq hu hn
  rw [frob_S_S] at h
  have : ∀ v, ∑ w, ManyInOneCap.P 1 (⟪up (x w), up (x v)⟫_ℝ ^ 2) = 3 / 2 * (∑ w, (x v ⬝ᵥ x w) ^ 2) - 15 := fun v => by
    simp only [P_one, inner_up, dotProduct_comm (x _) (x v)]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [hn]; ring
  rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_sub_distrib, ← Finset.mul_sum, h]; simp [hn]; ring

theorem total_integrable (hu : UnitRays x) : ∀ v, Integrable (fun q : E3 => ManyInOneCap.P 1 (⟪up (x v), q⟫_ℝ ^ 2 / ‖q‖ ^ 2)) ballMeasure := fun v =>
  (ManyInOneCap.pe_integrable (OverlapIslands.leg 1) (norm_up (hu v))).div_const _

/-- **The bound (1).** -/
theorem delta_le (hu : UnitRays x) (hn : Fintype.card V = 30) (h9 : ∀ q : E3, (Finset.univ.filter fun v => Near q (up (x v))).card ≤ 9) : delta x ≤ 64 / 3 * (30 * c45 - 21) ^ 2 := by
  have hV := StarBases.ball_pos
  have d0 : 0 ≤ delta x := frob_self_nonneg _
  set G := √(3 / 2 * delta x) with hG
  have G0 : 0 ≤ G := Real.sqrt_nonneg _
  have G2 : G ^ 2 = 3 / 2 * delta x := Real.sq_sqrt (by positivity)
  have mc := fun v => StarBases.measurableSet_cap (up (x v))
  have It : Integrable (total x) ballMeasure := by unfold total; exact integrable_finset_sum _ fun v _ => total_integrable hu v
  have Ig : Integrable (fun q => G + total x q) ballMeasure := (integrable_const G).add It
  have vol : ∀ v, ballMeasure.real (cap (up (x v))) = 4 / 3 * Real.pi * (1 - c45) := fun v => by
    have := StarBases.sh_cap (a := up (x v)) (norm_ne_zero_iff.1 (by rw [norm_up (hu v)]; norm_num))
    unfold StarBases.sh at this; rw [div_eq_iff hV.ne'] at this; rw [this]; ring
  have all : ballMeasure.real Set.univ = 4 / 3 * Real.pi := by rw [Measure.real, TenBases.ballMeasure_univ, ENNReal.toReal_ofReal hV.le]
  have z : ∫ q, total x q ∂ballMeasure = 0 := by
    unfold total; rw [integral_finset_sum _ fun v _ => total_integrable hu v]
    exact Finset.sum_eq_zero fun v _ => ManyInOneCap.all_leg le_rfl (by norm_num) (norm_up (hu v))
  have capI : ∀ v, ∫ q in cap (up (x v)), G + total x q ∂ballMeasure = 4 / 3 * Real.pi * (G * (1 - c45) + c45 / 4 * ∑ w, ManyInOneCap.P 1 (⟪up (x w), up (x v)⟫_ℝ ^ 2)) := fun v => by
    rw [integral_add (integrable_const G) It.integrableOn, setIntegral_const, vol, smul_eq_mul]
    unfold total
    rw [integral_finset_sum _ fun w _ => (total_integrable hu w).integrableOn, Finset.sum_congr rfl fun w _ => ManyInOneCap.cap_leg le_rfl (by norm_num) (norm_up (hu v)) (norm_up (hu w)), J_one,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have key : 0 ≤ ∫ q, 9 * (G + total x q) - ∑ v, (cap (up (x v))).indicator (fun q => G + total x q) q ∂ballMeasure := by
    refine integral_nonneg_of_ae ?_
    have ne : ∀ᵐ q ∂ballMeasure, q ≠ (0 : E3) := by
      have : ballMeasure {(0 : E3)} = 0 := le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by simp)) bot_le
      exact compl_mem_ae_iff.2 this
    filter_upwards [ne] with q q0
    have s : ∑ v, (cap (up (x v))).indicator (fun q => G + total x q) q = ((Finset.univ.filter fun v => Near q (up (x v))).card : ℝ) * (G + total x q) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ => by rw [Set.indicator_apply]; rfl
    have h := h9 q
    have h : ((Finset.univ.filter fun v => Near q (up (x v))).card : ℝ) ≤ 9 := by exact_mod_cast h
    have a := abs_le.1 (Real.abs_le_sqrt (total_sq_le hu hn q0))
    show (0 : ℝ) ≤ 9 * (G + total x q) - ∑ v, (cap (up (x v))).indicator (fun q => G + total x q) q
    rw [s, ← sub_mul]
    exact mul_nonneg (by linarith) (by linarith [a.1])
  rw [integral_sub (Ig.const_mul 9) (integrable_finset_sum _ fun v _ => Ig.indicator (mc v)), integral_const_mul, integral_add (integrable_const G) It, z, integral_const, all, integral_finset_sum _ fun v _ => Ig.indicator (mc v),
    Finset.sum_congr rfl fun v _ => (integral_indicator (mc v)).trans (capI v), ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, double_sum hu hn] at key
  simp only [smul_eq_mul, add_zero, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul] at key
  have key : 0 ≤ G * (30 * c45 - 21) - 3 / 8 * c45 * delta x := by
    refine nonneg_of_mul_nonneg_right (a := 4 / 3 * Real.pi) ?_ hV
    push_cast at key; linarith
  have c2 := StarBases.c45_sq
  have c0 := StarBases.c45_gt
  rcases d0.eq_or_lt with k | k
  · rw [← k]; positivity
  have a : (3 / 8 * c45 * delta x) ^ 2 ≤ (G * (30 * c45 - 21)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have b : (3 / 8 * c45 * delta x) ^ 2 = 9 / 128 * delta x * delta x := by rw [mul_pow, mul_pow, c2]; ring
  rw [b, mul_pow, G2] at a
  have : 9 / 128 * delta x ≤ 3 / 2 * (30 * c45 - 21) ^ 2 := le_of_mul_le_mul_right (by linarith) k
  linarith

/-- The number. -/
theorem bound_lt : 64 / 3 * (30 * c45 - 21) ^ 2 < 97 / 100 := by
  have c2 := StarBases.c45_sq
  have c : (0.707106777 : ℝ) < c45 := by unfold StarBases.c45; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have : (30 * c45 - 21) ^ 2 = 891 - 1260 * c45 := by linear_combination 900 * c2
  rw [this]; linarith

end EightyAngles
