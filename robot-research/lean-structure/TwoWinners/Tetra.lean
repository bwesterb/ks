import WeightedWinners.Single
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The share of a cone is at least that of a tetrahedron in the ball -/

open MeasureTheory Set
open scoped InnerProductSpace
open TriangleRules (E)

namespace TwoWinners

open Polygon (Frame)
open StarBases (sh sh_mono)

/-- The open simplex. -/
def Simp : Set (Fin 3 → ℝ) := {l | (∀ i, 0 < l i) ∧ ∑ i, l i < 1}

theorem simp_volume : ENNReal.ofReal (1 / 6) ≤ volume Simp := by
  -- the octahedron
  have h1 := volume_sum_rpow_lt_one (Fin 3) (p := 1) le_rfl
  have e1 : ENNReal.ofReal ((2 * Real.Gamma (1 / 1 + 1)) ^ Fintype.card (Fin 3) /
      Real.Gamma (Fintype.card (Fin 3) / 1 + 1)) = ENNReal.ofReal (8 * (1 / 6)) := by
    congr 1
    have g1 : Real.Gamma (1 / 1 + 1) = 1 := by
      rw [show (1 / 1 + 1 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp
    have g2 : Real.Gamma (Fintype.card (Fin 3) / 1 + 1) = 6 := by
      rw [show ((Fintype.card (Fin 3) : ℝ) / 1 + 1 : ℝ) = (3 : ℕ) + 1 by simp, Real.Gamma_nat_eq_factorial]
      simp [Nat.factorial]
    rw [g1, g2]; norm_num
  rw [e1] at h1
  simp only [Real.rpow_one] at h1
  let sg : Bool → ℝ := fun t => if t then 1 else -1
  let D : (Fin 3 → Bool) → (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := fun ε => Matrix.toLin' (Matrix.diagonal fun i => sg (ε i))
  have vD : ∀ ε, volume (D ε '' Simp) = volume Simp := by
    intro ε
    rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_diagonal, Finset.abs_prod]
    have : ∀ i, |sg (ε i)| = 1 := fun i => by dsimp only [sg]; split_ifs <;> simp
    simp [this]
  have cover : {x : Fin 3 → ℝ | ∑ i, |x i| < 1} ⊆ (⋃ ε ∈ (Finset.univ : Finset (Fin 3 → Bool)), D ε '' Simp) ∪
      ⋃ i ∈ (Finset.univ : Finset (Fin 3)), {x : Fin 3 → ℝ | x i = 0} := by
    intro x hx
    by_cases h0 : ∃ i, x i = 0
    · right; obtain ⟨i, hi⟩ := h0; simp only [Finset.mem_univ, iUnion_true, mem_iUnion]; exact ⟨i, hi⟩
    · left
      push Not at h0
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
      refine ⟨fun i => decide (0 < x i), fun i => |x i|, ⟨fun i => abs_pos.2 (h0 i), hx⟩, ?_⟩
      ext i
      simp only [D, Matrix.toLin'_apply, Matrix.mulVec_diagonal, sg, decide_eq_true_eq]
      split_ifs with h
      · rw [abs_of_pos h, one_mul]
      · rw [abs_of_nonpos (not_lt.1 h)]; ring
  have h2 := measure_mono (μ := volume) cover
  rw [h1] at h2
  have h3 : volume (⋃ i ∈ (Finset.univ : Finset (Fin 3)), {x : Fin 3 → ℝ | x i = 0}) = 0 := by
    refine le_antisymm ((measure_biUnion_finset_le _ _).trans (Finset.sum_nonpos fun i _ => le_of_eq ?_)) bot_le
    exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i 0
  have h4 := h2.trans ((measure_union_le _ _).trans (add_le_add (measure_biUnion_finset_le _ _) h3.le))
  simp only [vD, Finset.sum_const, add_zero, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul] at h4
  rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 8 = 8 by norm_num,
    show (((2 ^ 3 : ℕ)) : ENNReal) = 8 by norm_num] at h4
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h4

/-- The coordinates of a direction in a frame, as a function. -/
noncomputable def cf (a b c p : E) : Fin 3 → ℝ := ![⟪p, a⟫_ℝ, ⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ]

theorem cf_preserving {a b c : E} (h : Frame a b c) : MeasurePreserving (cf a b c) volume volume := by
  have hon : Orthonormal ℝ ![a, b, c] := by
    have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
    have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
    have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h.na, h.nb, h.nc, h.ab, h.ac, h.bc, ba, ca, cb]
  let e : OrthonormalBasis (Fin 3) ℝ E := OrthonormalBasis.mk hon
    (by rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)])
  have he : ∀ i, e i = ![a, b, c] i := fun i => by simp only [e]; rw [OrthonormalBasis.coe_mk]
  have : cf a b c = WithLp.ofLp ∘ e.repr := by
    funext p; ext i
    simp only [Function.comp_apply]
    rw [e.repr_apply_apply, he, real_inner_comm]
    fin_cases i <;> rfl
  rw [this]
  exact (PiLp.volume_preserving_ofLp (Fin 3)).comp e.measurePreserving_repr

theorem cf_norm {a b c : E} (h : Frame a b c) (p : E) : ‖p‖ ^ 2 = ∑ i, cf a b c p i ^ 2 := by
  rw [h.norm_sq, Fin.sum_univ_three]; rfl

/-- **The share of a cone** spanned by three vectors (rows of `V`, coordinates in the frame) of lengths at
most `r 0, r 1, r 2`: at least `|det V| / (8 π r 0 r 1 r 2)`. -/
theorem cone_ge {a b c : E} (h : Frame a b c) (V : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3 → ℝ)
    (r0 : ∀ i, 0 < r i) (hr : ∀ i, ∑ j, V i j ^ 2 ≤ r i ^ 2) :
    |V.det| / (8 * Real.pi * (r 0 * r 1 * r 2)) ≤
      sh {p | ∃ l : Fin 3 → ℝ, (∀ i, 0 < l i) ∧ ∀ j, cf a b c p j = ∑ i, l i * V i j} := by
  set S := {p | ∃ l : Fin 3 → ℝ, (∀ i, 0 < l i) ∧ ∀ j, cf a b c p j = ∑ i, l i * V i j} with hS
  let M : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.diagonal fun i => (r i)⁻¹) * V
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M.transpose
  have hL : ∀ l j, L l j = ∑ i, l i * ((r i)⁻¹ * V i j) := by
    intro l j
    simp only [L, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.diagonal_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have dL : |LinearMap.det L| = |V.det| / (r 0 * r 1 * r 2) := by
    simp only [L, M]
    rw [LinearMap.det_toLin', Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal, abs_mul,
      Fin.prod_univ_three, abs_of_pos (by have := r0 0; have := r0 1; have := r0 2; positivity)]
    have := (r0 0).ne'; have := (r0 1).ne'; have := (r0 2).ne'
    field_simp
  have sub : cf a b c ⁻¹' (L '' Simp) ⊆ S ∩ Metric.ball 0 1 := by
    rintro p ⟨l, ⟨l0, l1⟩, hp⟩
    refine ⟨⟨fun i => l i * (r i)⁻¹, fun i => mul_pos (l0 i) (inv_pos.2 (r0 i)), fun j => ?_⟩, ?_⟩
    · rw [← hp, hL]; exact Finset.sum_congr rfl fun i _ => by ring
    · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg p), cf_norm h, ← hp]
      -- the triangle inequality in `EuclideanSpace`
      let w : Fin 3 → E := fun i => WithLp.toLp 2 fun j => (r i)⁻¹ * V i j
      have nw : ∀ i, ‖w i‖ ≤ 1 := by
        intro i
        rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        simp only [w, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
        have := hr i; have h0 := r0 i
        rw [inv_pow, inv_mul_le_one₀ (by positivity)]; exact this
      have e : ∑ j, L l j ^ 2 = ‖∑ i, l i • w i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.norm_eq_abs, sq_abs, hL]; congr 1
      rw [e, sq_lt_one_iff₀ (norm_nonneg _)]
      calc ‖∑ i, l i • w i‖ ≤ ∑ i, ‖l i • w i‖ := norm_sum_le _ _
        _ ≤ ∑ i, l i := Finset.sum_le_sum fun i _ => by
            rw [norm_smul, Real.norm_of_nonneg (l0 i).le]
            exact mul_le_of_le_one_right (l0 i).le (nw i)
        _ < 1 := l1
  have vol : ENNReal.ofReal (|V.det| / (r 0 * r 1 * r 2) * (1 / 6)) ≤ TenBases.ballMeasure S := by
    rw [TenBases.ballMeasure, Measure.restrict_apply' measurableSet_ball]
    refine le_trans ?_ (measure_mono sub)
    by_cases d0 : V.det = 0
    · rw [d0]; simp
    have mL : MeasurableSet (L '' Simp) := by
      have inj : Function.Injective L := by
        have : LinearMap.det L ≠ 0 := by
          rw [← abs_pos, dL]; have := r0 0; have := r0 1; have := r0 2; have := abs_pos.2 d0; positivity
        exact (LinearEquiv.ofIsUnitDet (f := L) (v := Pi.basisFun ℝ (Fin 3)) (v' := Pi.basisFun ℝ (Fin 3)) (by
          rw [LinearMap.det_toMatrix]; exact this.isUnit)).injective
      have mS : MeasurableSet Simp := by
        unfold Simp; rw [ofPred_and, ofPred_forall]
        exact (MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) (by fun_prop)).inter
          (measurableSet_lt (by fun_prop) (by fun_prop))
      exact mS.image_of_continuousOn_injOn (LinearMap.continuous_of_finiteDimensional L).continuousOn inj.injOn
    rw [(cf_preserving h).measure_preimage mL.nullMeasurableSet, Measure.addHaar_image_linearMap, dL,
      ENNReal.ofReal_mul (by have := r0 0; have := r0 1; have := r0 2; positivity)]
    gcongr
    exact simp_volume
  have fin : TenBases.ballMeasure S ≠ ⊤ := by
    rw [TenBases.ballMeasure, Measure.restrict_apply' measurableSet_ball]
    exact ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have := (ENNReal.ofReal_le_iff_le_toReal fin).1 vol
  unfold sh Measure.real
  rw [le_div_iff₀ StarBases.ball_pos]
  refine le_trans (le_of_eq ?_) this
  have := (r0 0).ne'; have := (r0 1).ne'; have := (r0 2).ne'
  field_simp; ring

end TwoWinners
