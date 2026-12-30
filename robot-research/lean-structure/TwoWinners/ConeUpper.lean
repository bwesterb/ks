import TwoWinners.Tetra
import TwoWinners.Corner

/-! # The share of a cone is at most that of a larger tetrahedron (for the sharpness only) -/

open MeasureTheory Set
open scoped InnerProductSpace
open TriangleRules (E)

namespace TwoWinners

open Polygon (Frame)
open StarBases (sh sh_mono sh_nonneg)

/-- The simplex with its three sides at 0. -/
def Simp0 : Set (Fin 3 → ℝ) := {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i < 1}

theorem measurable_Simp : MeasurableSet Simp := by
  unfold Simp; rw [ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

theorem measurable_Simp0 : MeasurableSet Simp0 := by
  unfold Simp0; rw [ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

theorem simp_volume_le : volume Simp ≤ ENNReal.ofReal (1 / 6) := by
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
  have s2 : ∀ t, sg t * sg t = 1 := fun t => by cases t <;> simp [sg]
  let D : (Fin 3 → Bool) → (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := fun ε => Matrix.toLin' (Matrix.diagonal fun i => sg (ε i))
  have Da : ∀ ε l i, D ε l i = sg (ε i) * l i := fun ε l i => by
    simp only [D, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have vD : ∀ ε, volume (D ε '' Simp) = volume Simp := by
    intro ε
    rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_diagonal, Finset.abs_prod]
    have : ∀ i, |sg (ε i)| = 1 := fun i => by dsimp only [sg]; split_ifs <;> simp
    simp [this]
  have inj : ∀ ε, Function.Injective (D ε) := by
    intro ε l l' h; funext i
    have := congrFun h i
    rw [Da, Da] at this
    have h2 := congrArg (sg (ε i) * ·) this
    simpa only [← mul_assoc, s2, one_mul] using h2
  have mD : ∀ ε, MeasurableSet (D ε '' Simp) := fun ε =>
    measurable_Simp.image_of_continuousOn_injOn (LinearMap.continuous_of_finiteDimensional _).continuousOn (inj ε).injOn
  have dis : Pairwise (Function.onFun Disjoint fun ε => D ε '' Simp) := by
    intro ε ε' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨l, hl, rfl⟩ ⟨l', hl', h⟩
    refine hne (funext fun i => ?_)
    have := congrFun h i
    rw [Da, Da] at this
    have p := hl.1 i; have p' := hl'.1 i
    by_contra hc
    rcases h1 : ε i <;> rcases h2 : ε' i <;> rw [h1, h2] at this hc <;> simp [sg] at this hc <;> linarith
  have sub : (⋃ ε, D ε '' Simp) ⊆ {x : Fin 3 → ℝ | ∑ i, |x i| < 1} := by
    refine iUnion_subset fun ε => ?_
    rintro _ ⟨l, hl, rfl⟩
    have : ∀ i, |D ε l i| = l i := fun i => by
      rw [Da, abs_mul, abs_of_pos (hl.1 i)]; cases ε i <;> simp [sg]
    simp only [mem_ofPred_eq, this]; exact hl.2
  have h2 := measure_mono (μ := volume) sub
  rw [h1, measure_iUnion dis mD, tsum_fintype] at h2
  simp only [vD, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 8 = 8 by norm_num,
    show (((2 ^ 3 : ℕ)) : ENNReal) = 8 by norm_num] at h2
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

theorem simp0_volume_le : volume Simp0 ≤ ENNReal.ofReal (1 / 6) := by
  have cover : Simp0 ⊆ Simp ∪ ⋃ i ∈ (Finset.univ : Finset (Fin 3)), {x : Fin 3 → ℝ | x i = 0} := by
    intro x hx
    by_cases h0 : ∃ i, x i = 0
    · right; obtain ⟨i, hi⟩ := h0; simp only [Finset.mem_univ, iUnion_true, mem_iUnion]; exact ⟨i, hi⟩
    · push Not at h0
      exact Or.inl ⟨fun i => (hx.1 i).lt_of_ne' (h0 i), hx.2⟩
  have h3 : volume (⋃ i ∈ (Finset.univ : Finset (Fin 3)), {x : Fin 3 → ℝ | x i = 0}) = 0 := by
    refine le_antisymm ((measure_biUnion_finset_le _ _).trans (Finset.sum_nonpos fun i _ => le_of_eq ?_)) bot_le
    exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i 0
  refine (measure_mono cover).trans ((measure_union_le _ _).trans ?_)
  rw [h3, add_zero]; exact simp_volume_le

/-- **Upper bound**: if the three spanning vectors have at least the components `r i` along a unit vector `e`,
the share of their cone is at most `|det V| / (8 π r 0 r 1 r 2)`. -/
theorem cone_le {a b c : E} (h : Frame a b c) (V : Matrix (Fin 3) (Fin 3) ℝ) (r e : Fin 3 → ℝ)
    (r0 : ∀ i, 0 < r i) (he : ∑ j, e j ^ 2 ≤ 1) (hr : ∀ i, r i ≤ ∑ j, V i j * e j) (d0 : V.det ≠ 0) :
    sh {p | ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ ∀ j, cf a b c p j = ∑ i, l i * V i j} ≤
      |V.det| / (8 * Real.pi * (r 0 * r 1 * r 2)) := by
  set S := {p | ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ ∀ j, cf a b c p j = ∑ i, l i * V i j} with hS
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
  have sub : S ∩ Metric.ball 0 1 ⊆ cf a b c ⁻¹' (L '' Simp0) := by
    rintro p ⟨⟨l, l0, hp⟩, hb⟩
    refine ⟨fun i => l i * r i, ⟨fun i => mul_nonneg (l0 i) (r0 i).le, ?_⟩, ?_⟩
    · have n1 : ‖p‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg p)).2 (mem_ball_zero_iff.1 hb)
      rw [cf_norm h] at n1
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (cf a b c p) e
      have k : (∑ j, cf a b c p j * e j) ^ 2 < 1 := by
        refine cs.trans_lt ((mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) he).trans_lt n1)
      have k1 : ∑ j, cf a b c p j * e j < 1 := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 k)).2
      refine lt_of_le_of_lt ?_ k1
      have : ∑ j, cf a b c p j * e j = ∑ i, l i * ∑ j, V i j * e j := by
        simp only [hp, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (l0 i)
    · funext j; rw [hL, hp]
      exact Finset.sum_congr rfl fun i _ => by have := (r0 i).ne'; field_simp
  have inj : Function.Injective L := by
    have : LinearMap.det L ≠ 0 := by
      rw [← abs_pos, dL]; have := r0 0; have := r0 1; have := r0 2; have := abs_pos.2 d0; positivity
    exact (LinearEquiv.ofIsUnitDet (f := L) (v := Pi.basisFun ℝ (Fin 3)) (v' := Pi.basisFun ℝ (Fin 3)) (by
      rw [LinearMap.det_toMatrix]; exact this.isUnit)).injective
  have mL : MeasurableSet (L '' Simp0) :=
    measurable_Simp0.image_of_continuousOn_injOn (LinearMap.continuous_of_finiteDimensional L).continuousOn inj.injOn
  have q0 : 0 ≤ |V.det| / (r 0 * r 1 * r 2) := by have := r0 0; have := r0 1; have := r0 2; positivity
  have vol : TenBases.ballMeasure S ≤ ENNReal.ofReal (|V.det| / (r 0 * r 1 * r 2) * (1 / 6)) := by
    rw [TenBases.ballMeasure, Measure.restrict_apply' measurableSet_ball]
    refine (measure_mono sub).trans ?_
    rw [(cf_preserving h).measure_preimage mL.nullMeasurableSet, Measure.addHaar_image_linearMap, dL,
      ENNReal.ofReal_mul q0]
    gcongr
    exact simp0_volume_le
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top vol
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  unfold sh Measure.real
  rw [div_le_iff₀ StarBases.ball_pos]
  refine this.trans (le_of_eq ?_)
  have := (r0 0).ne'; have := (r0 1).ne'; have := (r0 2).ne'
  field_simp; ring

end TwoWinners
