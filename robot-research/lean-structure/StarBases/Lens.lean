import StarBases.Caps

/-!
# The thin region near the point where two caps touch

`a ⟂ b` unit vectors: the share of the directions less than 45 degrees from `a` and at most
`arccos (0.91/√2) ≈ 49.95` degrees from `b` is at most `Kc ≈ 0.01134`.
(The method of `TenBases/PairBound.lean`: slices orthogonal to `a + b`.)
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace StarBases

open TenBases

/-- One of the four pieces of the region, in coordinates along `a + b`, `a × b`, `a - b`. -/
def WL : Set (ℝ × ℝ × ℝ) :=
  {x | 0 < x.1 ∧ x.1 < 1 ∧ x.2.1 ^ 2 ≤ 2 * x.1 * x.2.2 ∧
    x.2.2 * (1.985 * x.1) ≤ 0.1719 * x.1 ^ 2 - 0.8281 * x.2.1 ^ 2}

lemma measurableSet_WL : MeasurableSet WL := by
  unfold WL
  simp only [Set.ofPred_and]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))))

lemma lens_integral (u : ℝ) (hu : 0 < u) :
    ∫ z in (-(0.308 * u))..(0.308 * u), 0.914 * (0.308 ^ 2 * u ^ 2 - z ^ 2) / u
      = 0.914 * (4 / 3) * 0.308 ^ 3 * u ^ 2 := by
  have h : (fun z : ℝ => 0.914 * (0.308 ^ 2 * u ^ 2 - z ^ 2) / u)
      = fun z => 0.914 * 0.308 ^ 2 * u ^ 2 / u - 0.914 / u * z ^ 2 := by
    funext z; ring
  rw [h, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
  have hu' : u ≠ 0 := hu.ne'
  simp only [smul_eq_mul]
  field_simp
  ring

lemma lens_slice (u : ℝ) :
    (volume : Measure (ℝ × ℝ)) (Prod.mk u ⁻¹' WL)
      ≤ (Ioc (0:ℝ) 1).indicator
          (fun u => ENNReal.ofReal (0.914 * (4 / 3) * 0.308 ^ 3 * u ^ 2)) u := by
  by_cases hu : 0 < u ∧ u < 1
  swap
  · have : Prod.mk u ⁻¹' WL = ∅ := by
      ext x; simp only [WL, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hu ⟨h.1, h.2.1⟩
    simp [this]
  obtain ⟨hu0, hu1⟩ := hu
  rw [indicator_of_mem (by exact ⟨hu0, hu1.le⟩)]
  have hm : MeasurableSet (Prod.mk u ⁻¹' WL) := measurable_prodMk_left measurableSet_WL
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hnn : ∀ z ∈ Icc (-(0.308 * u)) (0.308 * u),
      0 ≤ 0.914 * (0.308 ^ 2 * u ^ 2 - z ^ 2) / u := by
    intro z hz
    have : z ^ 2 ≤ (0.308 * u) ^ 2 := sq_le_sq' hz.1 hz.2
    rw [mul_pow] at this
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) hu0.le
  calc ∫⁻ z, volume (Prod.mk z ⁻¹' (Prod.mk u ⁻¹' WL))
      ≤ ∫⁻ z, (Icc (-(0.308 * u)) (0.308 * u)).indicator
          (fun z => ENNReal.ofReal (0.914 * (0.308 ^ 2 * u ^ 2 - z ^ 2) / u)) z := by
        apply lintegral_mono
        intro z
        have hsub : Prod.mk z ⁻¹' (Prod.mk u ⁻¹' WL)
            ⊆ Icc (z ^ 2 / (2 * u)) ((0.1719 * u ^ 2 - 0.8281 * z ^ 2) / (1.985 * u)) := by
          intro w hw
          simp only [WL, mem_preimage, mem_ofPred_eq] at hw
          refine ⟨?_, ?_⟩
          · rw [div_le_iff₀ (by positivity)]; linarith [hw.2.2.1]
          · rw [le_div_iff₀ (by positivity)]; exact hw.2.2.2
        by_cases hz : z ^ 2 ≤ (0.308 * u) ^ 2
        · have hz' : z ∈ Icc (-(0.308 * u)) (0.308 * u) := by
            have := abs_le_of_sq_le_sq' hz (by positivity)
            exact ⟨this.1, this.2⟩
          rw [indicator_of_mem hz']
          refine (measure_mono hsub).trans ?_
          rw [Real.volume_Icc]
          apply ENNReal.ofReal_le_ofReal
          have e : (0.1719 * u ^ 2 - 0.8281 * z ^ 2) / (1.985 * u) - z ^ 2 / (2 * u)
              = (0.1719 / 1.985 * u ^ 2 - (0.8281 / 1.985 + 1 / 2) * z ^ 2) / u := by
            field_simp; ring
          rw [e]
          apply div_le_div_of_nonneg_right _ hu0.le
          nlinarith [sq_nonneg u, sq_nonneg z]
        · have : Prod.mk z ⁻¹' (Prod.mk u ⁻¹' WL) = ∅ := by
            ext w; simp only [WL, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨-, -, h3, h4⟩
            apply hz
            nlinarith [sq_nonneg u, sq_nonneg z]
          simp [this]
    _ = ∫⁻ z in Icc (-(0.308 * u)) (0.308 * u),
          ENNReal.ofReal (0.914 * (0.308 ^ 2 * u ^ 2 - z ^ 2) / u) :=
        lintegral_indicator measurableSet_Icc _
    _ = ENNReal.ofReal (∫ z in Icc (-(0.308 * u)) (0.308 * u),
          0.914 * (0.308 ^ 2 * u ^ 2 - z ^ 2) / u) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
        · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnn)
    _ = ENNReal.ofReal (0.914 * (4 / 3) * 0.308 ^ 3 * u ^ 2) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          lens_integral u hu0]

lemma volume_WL : volume WL ≤ ENNReal.ofReal (0.914 * (4 / 9) * 0.308 ^ 3) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_WL]
  calc ∫⁻ u, volume (Prod.mk u ⁻¹' WL)
      ≤ ∫⁻ u, (Ioc (0:ℝ) 1).indicator
          (fun u => ENNReal.ofReal (0.914 * (4 / 3) * 0.308 ^ 3 * u ^ 2)) u :=
        lintegral_mono lens_slice
    _ = ∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal (0.914 * (4 / 3) * 0.308 ^ 3 * u ^ 2) :=
        lintegral_indicator measurableSet_Ioc _
    _ = ENNReal.ofReal (∫ u in Ioc (0:ℝ) 1, 0.914 * (4 / 3) * 0.308 ^ 3 * u ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · exact Filter.Eventually.of_forall (fun u => by positivity)
    _ = ENNReal.ofReal (0.914 * (4 / 9) * 0.308 ^ 3) := by
        rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
          integral_pow]
        congr 1; norm_num

/-- One of the four pieces, for an orthonormal pair `g₁, g₂`. -/
def PL (g₁ g₂ : E) : Set E :=
  {p | 0 < ⟪p, g₁⟫_ℝ ∧ 0 ≤ ⟪p, g₂⟫_ℝ ∧ ⟪p, g₂⟫_ℝ < ⟪p, g₁⟫_ℝ ∧
    ‖p‖ ^ 2 < (⟪p, g₁⟫_ℝ + ⟪p, g₂⟫_ℝ) ^ 2 ∧
    0.8281 * ‖p‖ ^ 2 < (⟪p, g₁⟫_ℝ - ⟪p, g₂⟫_ℝ) ^ 2}

lemma volume_PL (g₁ g₂ : E) (h₁ : ‖g₁‖ = 1) (h₂ : ‖g₂‖ = 1) (h₁₂ : ⟪g₁, g₂⟫_ℝ = 0) :
    volume (PL g₁ g₂ ∩ Metric.ball 0 1) ≤ ENNReal.ofReal (0.914 * (4 / 9) * 0.308 ^ 3) := by
  have hon : Orthonormal ℝ (({0, 2} : Set (Fin 3)).domRestrict ![g₁, 0, g₂]) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have h21 : ⟪g₂, g₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact h₁₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [Set.domRestrict, h₁₂, h21, h₁, h₂]
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ E = Fintype.card (Fin 3))
  have hb0 : b 0 = g₁ := by simpa using hb 0 (by simp)
  have hb2 : b 2 = g₂ := by simpa using hb 2 (by simp)
  let Φ : E → ℝ × ℝ × ℝ := fun p => (⟪b 0, p⟫_ℝ, ⟪b 1, p⟫_ℝ, ⟪b 2, p⟫_ℝ)
  have hΦ : MeasurePreserving Φ volume volume := by
    have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_preserving_finTwoArrow ℝ)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      ((PiLp.volume_preserving_ofLp (Fin 3)).comp b.measurePreserving_repr))
    have he : Φ = (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ))) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ∘ (WithLp.ofLp ∘ b.repr) := by
      funext p
      simp only [Φ, Function.comp_apply, Prod.map, id]
      rw [← b.repr_apply_apply, ← b.repr_apply_apply, ← b.repr_apply_apply]
      rfl
    rw [he]; exact h
  calc volume (PL g₁ g₂ ∩ Metric.ball 0 1) ≤ volume (Φ ⁻¹' WL) := by
        apply measure_mono
        rintro p ⟨⟨hp1, hp2, hp3, hp4, hp5⟩, hp⟩
        have hn : ‖p‖ ^ 2 = ⟪b 0, p⟫_ℝ ^ 2 + ⟪b 1, p⟫_ℝ ^ 2 + ⟪b 2, p⟫_ℝ ^ 2 := by
          have := b.sum_sq_norm_inner_right p
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at this
          exact this.symm
        have hlt : ‖p‖ < 1 := by simpa using hp
        have hn1 : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
        subst hb0; subst hb2
        have c0 : ⟪p, b 0⟫_ℝ = ⟪b 0, p⟫_ℝ := real_inner_comm _ _
        have c2 : ⟪p, b 2⟫_ℝ = ⟪b 2, p⟫_ℝ := real_inner_comm _ _
        simp only [c0, c2] at hp1 hp2 hp3 hp4 hp5
        simp only [WL, mem_preimage, mem_ofPred_eq, Φ]
        set U := ⟪b 0, p⟫_ℝ
        set Z := ⟪b 1, p⟫_ℝ
        set V := ⟪b 2, p⟫_ℝ
        rw [hn] at hp4 hp5
        have h6 : V ≤ 0.08726 * U := by
          by_contra h
          have h := not_le.mp h
          have := mul_nonneg (sub_nonneg.mpr h.le)
            (by linarith : 0 ≤ 2 * U - 0.1719 * (V + 0.08726 * U))
          nlinarith [sq_nonneg Z, sq_nonneg U, mul_pos hp1 hp1]
        refine ⟨hp1, ?_, by linarith, ?_⟩
        · nlinarith [sq_nonneg Z, sq_nonneg V]
        · nlinarith [mul_nonneg hp2 (sub_nonneg.mpr h6)]
    _ = volume WL := hΦ.measure_preimage measurableSet_WL.nullMeasurableSet
    _ ≤ _ := volume_WL

/-- Upper bound for the share of the lens region: `0.01134`. -/
noncomputable def Kc : ℝ := 0.01134

set_option maxHeartbeats 800000 in
/-- `a ⟂ b`: the share of the directions less than 45 degrees from `a` and with
`cos² > 0.8281/2` to `b` is at most `0.01134`. -/
lemma sh_lens (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    sh {p | Near p a ∧ 0.8281 / 2 * ‖p‖ ^ 2 < ⟪p, b⟫_ℝ ^ 2} ≤ Kc := by
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  set s : ℝ := (Real.sqrt 2)⁻¹ with hs
  have hss : s * s = 1 / 2 := by
    rw [hs, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  set e₁ : E := s • (a + b) with he₁
  set e₂ : E := s • (a - b) with he₂
  have n1 : ‖e₁‖ = 1 := norm_one_of_inner (by
    simp only [he₁, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, haa, hbb,
      hab, hba, conj_trivial]; linear_combination 2 * hss)
  have n2 : ‖e₂‖ = 1 := norm_one_of_inner (by
    simp only [he₂, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, haa, hbb,
      hab, hba, conj_trivial]; linear_combination 2 * hss)
  have o12 : ⟪e₁, e₂⟫_ℝ = 0 := by
    simp only [he₁, he₂, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, haa,
      hbb, hab, hba, conj_trivial]; ring
  have o21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact o12
  set A := {p : E | Near p a ∧ 0.8281 / 2 * ‖p‖ ^ 2 < ⟪p, b⟫_ℝ ^ 2} with hA
  have hsub : A ∩ Metric.ball 0 1 ⊆
      (PL e₁ e₂ ∩ Metric.ball 0 1) ∪ (PL e₂ e₁ ∩ Metric.ball 0 1) ∪
      (PL (-e₁) (-e₂) ∩ Metric.ball 0 1) ∪ (PL (-e₂) (-e₁) ∩ Metric.ball 0 1) := by
    rintro p ⟨⟨hp1, hp2⟩, hp⟩
    have hp1 := (near_unit ha).mp hp1
    have hU : ⟪p, e₁⟫_ℝ = s * (⟪p, a⟫_ℝ + ⟪p, b⟫_ℝ) := by
      simp only [he₁, inner_smul_right, inner_add_right]
    have hW : ⟪p, e₂⟫_ℝ = s * (⟪p, a⟫_ℝ - ⟪p, b⟫_ℝ) := by
      simp only [he₂, inner_smul_right, inner_sub_right]
    have hbes := bessel_two e₁ e₂ n1 n2 o12 p
    simp only [PL, mem_union, mem_inter_iff, mem_ofPred_eq, inner_neg_right, hp, and_true]
    have hsum : (⟪p, e₁⟫_ℝ + ⟪p, e₂⟫_ℝ) ^ 2 = 2 * ⟪p, a⟫_ℝ ^ 2 := by
      rw [hU, hW]; linear_combination 4 * ⟪p, a⟫_ℝ ^ 2 * hss
    have hdif : (⟪p, e₁⟫_ℝ - ⟪p, e₂⟫_ℝ) ^ 2 = 2 * ⟪p, b⟫_ℝ ^ 2 := by
      rw [hU, hW]; linear_combination 4 * ⟪p, b⟫_ℝ ^ 2 * hss
    set U := ⟪p, e₁⟫_ℝ
    set V := ⟪p, e₂⟫_ℝ
    have q1 : ‖p‖ ^ 2 < (U + V) ^ 2 := by rw [hsum]; linarith
    have q2 : 0.8281 * ‖p‖ ^ 2 < (U - V) ^ 2 := by rw [hdif]; linarith
    have hUV : 0 < U * V := by linarith [show (U + V) ^ 2 = U ^ 2 + V ^ 2 + 2 * (U * V) by ring]
    have hne : U ≠ V := by
      intro h; rw [h, sub_self] at q2; nlinarith [sq_nonneg ‖p‖]
    have q1' : ‖p‖ ^ 2 < (V + U) ^ 2 := by rw [add_comm]; exact q1
    have q2' : 0.8281 * ‖p‖ ^ 2 < (V - U) ^ 2 := by rw [show (V - U) ^ 2 = (U - V) ^ 2 by ring]; exact q2
    have q3 : ‖p‖ ^ 2 < (-U + -V) ^ 2 := by rw [show (-U + -V) ^ 2 = (U + V) ^ 2 by ring]; exact q1
    have q4 : 0.8281 * ‖p‖ ^ 2 < (-U - -V) ^ 2 := by rw [show (-U - -V) ^ 2 = (U - V) ^ 2 by ring]; exact q2
    have q3' : ‖p‖ ^ 2 < (-V + -U) ^ 2 := by rw [show (-V + -U) ^ 2 = (U + V) ^ 2 by ring]; exact q1
    have q4' : 0.8281 * ‖p‖ ^ 2 < (-V - -U) ^ 2 := by rw [show (-V - -U) ^ 2 = (U - V) ^ 2 by ring]; exact q2
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hUV with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (Or.inl (Or.inr ⟨h2, h1.le, h, q1', q2'⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨h1, h2.le, h, q1, q2⟩))
    · exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith, q3, q4⟩)
    · exact Or.inr ⟨by linarith, by linarith, by linarith, q3', q4'⟩
  have v1 := volume_PL e₁ e₂ n1 n2 o12
  have v2 := volume_PL e₂ e₁ n2 n1 o21
  have v3 := volume_PL (-e₁) (-e₂) (by rw [norm_neg]; exact n1) (by rw [norm_neg]; exact n2)
    (by rw [inner_neg_neg]; exact o12)
  have v4 := volume_PL (-e₂) (-e₁) (by rw [norm_neg]; exact n2) (by rw [norm_neg]; exact n1)
    (by rw [inner_neg_neg]; exact o21)
  have hr : (0 : ℝ) ≤ 0.914 * (4 / 9) * 0.308 ^ 3 := by norm_num
  have hm : ballMeasure A ≤ ENNReal.ofReal (4 * (0.914 * (4 / 9) * 0.308 ^ 3)) := by
    unfold ballMeasure
    rw [Measure.restrict_apply' measurableSet_ball]
    calc volume (A ∩ Metric.ball 0 1) ≤ _ := measure_mono hsub
      _ ≤ ENNReal.ofReal (0.914 * (4 / 9) * 0.308 ^ 3) + ENNReal.ofReal (0.914 * (4 / 9) * 0.308 ^ 3)
            + ENNReal.ofReal (0.914 * (4 / 9) * 0.308 ^ 3)
            + ENNReal.ofReal (0.914 * (4 / 9) * 0.308 ^ 3) := by
          refine (measure_union_le _ _).trans (add_le_add ?_ v4)
          refine (measure_union_le _ _).trans (add_le_add ?_ v3)
          exact (measure_union_le _ _).trans (add_le_add v1 v2)
      _ = _ := by
          rw [← ENNReal.ofReal_add hr hr, ← ENNReal.ofReal_add (by linarith) hr,
            ← ENNReal.ofReal_add (by linarith) hr]
          congr 1; ring
  have h2 : ballMeasure.real A ≤ 4 * (0.914 * (4 / 9) * 0.308 ^ 3) :=
    ENNReal.toReal_le_of_le_ofReal (by linarith) hm
  unfold sh Kc
  rw [div_le_iff₀ ball_pos]
  have := Real.pi_gt_d4
  linarith

end StarBases
