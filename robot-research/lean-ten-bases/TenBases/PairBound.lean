import TenBases.Defs

/-!
Upper bound for the volume of the pair events (stage 3a).
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace TenBases

/-- `ρ = √(18/607)`. -/
noncomputable def rho : ℝ := Real.sqrt (18 / 607)

lemma rho_pos : 0 < rho := Real.sqrt_pos.2 (by norm_num)

lemma rho_sq : rho ^ 2 = 18 / 607 := Real.sq_sqrt (by norm_num)

/-- The coordinate region containing one eighth of the pair event:
coordinates `(u, (z, w))`. -/
def W : Set (ℝ × ℝ × ℝ) :=
  {x | 0 < x.1 ∧ x.1 < 1 ∧ 607 * x.2.1 ^ 2 ≤ 18 * x.1 ^ 2 ∧ 0 ≤ x.2.2 ∧
    x.2.2 * (1232 * x.1) ≤ 18 * x.1 ^ 2 - 607 * x.2.1 ^ 2}

lemma measurableSet_W : MeasurableSet W := by
  unfold W
  simp only [Set.ofPred_and]
  refine (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop)))))

lemma inner_integral (u : ℝ) (hu : 0 < u) :
    ∫ z in (-(rho * u))..(rho * u), (18 * u ^ 2 - 607 * z ^ 2) / (1232 * u)
      = 3 * rho / 154 * u ^ 2 := by
  have h : (fun z : ℝ => (18 * u ^ 2 - 607 * z ^ 2) / (1232 * u))
      = fun z => 18 * u ^ 2 / (1232 * u) - 607 / (1232 * u) * z ^ 2 := by
    funext z; ring
  rw [h, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
  have h3 : rho ^ 3 = 18 / 607 * rho := by rw [pow_succ, rho_sq]
  have hu' : u ≠ 0 := hu.ne'
  simp only [smul_eq_mul]
  field_simp
  ring_nf
  rw [h3]; ring

/-- Area of a slice `u = const`. -/
lemma slice_le (u : ℝ) :
    (volume : Measure (ℝ × ℝ)) (Prod.mk u ⁻¹' W)
      ≤ (Ioc (0:ℝ) 1).indicator (fun u => ENNReal.ofReal (3 * rho / 154 * u ^ 2)) u := by
  by_cases hu : 0 < u ∧ u < 1
  swap
  · have : Prod.mk u ⁻¹' W = ∅ := by
      ext x; simp only [W, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hu ⟨h.1, h.2.1⟩
    simp [this]
  obtain ⟨hu0, hu1⟩ := hu
  rw [indicator_of_mem (by exact ⟨hu0, hu1.le⟩)]
  have hm : MeasurableSet (Prod.mk u ⁻¹' W) := measurable_prodMk_left measurableSet_W
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hnn : ∀ z ∈ Icc (-(rho * u)) (rho * u), 0 ≤ (18 * u ^ 2 - 607 * z ^ 2) / (1232 * u) := by
    intro z hz
    apply div_nonneg _ (by positivity)
    have : z ^ 2 ≤ (rho * u) ^ 2 := by
      apply sq_le_sq' hz.1 hz.2
    rw [mul_pow, rho_sq] at this
    linarith
  calc ∫⁻ z, volume (Prod.mk z ⁻¹' (Prod.mk u ⁻¹' W))
      ≤ ∫⁻ z, (Icc (-(rho * u)) (rho * u)).indicator
          (fun z => ENNReal.ofReal ((18 * u ^ 2 - 607 * z ^ 2) / (1232 * u))) z := by
        apply lintegral_mono
        intro z
        by_cases hz : 607 * z ^ 2 ≤ 18 * u ^ 2
        · have hz' : z ∈ Icc (-(rho * u)) (rho * u) := by
            have h1 : z ^ 2 ≤ (rho * u) ^ 2 := by rw [mul_pow, rho_sq]; linarith
            have := abs_le_of_sq_le_sq' h1 (by have := rho_pos; positivity)
            exact ⟨this.1, this.2⟩
          rw [indicator_of_mem hz']
          have hsub : Prod.mk z ⁻¹' (Prod.mk u ⁻¹' W)
              ⊆ Icc 0 ((18 * u ^ 2 - 607 * z ^ 2) / (1232 * u)) := by
            intro w hw
            simp only [W, mem_preimage, mem_ofPred_eq] at hw
            refine ⟨hw.2.2.2.1, ?_⟩
            rw [le_div_iff₀ (by positivity)]
            exact hw.2.2.2.2
          calc volume (Prod.mk z ⁻¹' (Prod.mk u ⁻¹' W))
              ≤ volume (Icc 0 ((18 * u ^ 2 - 607 * z ^ 2) / (1232 * u))) := measure_mono hsub
            _ = _ := by rw [Real.volume_Icc, sub_zero]
        · have : Prod.mk z ⁻¹' (Prod.mk u ⁻¹' W) = ∅ := by
            ext x; simp only [W, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro h; exact hz h.2.2.1
          simp [this]
    _ = ∫⁻ z in Icc (-(rho * u)) (rho * u),
          ENNReal.ofReal ((18 * u ^ 2 - 607 * z ^ 2) / (1232 * u)) :=
        lintegral_indicator measurableSet_Icc _
    _ = ENNReal.ofReal (∫ z in Icc (-(rho * u)) (rho * u),
          (18 * u ^ 2 - 607 * z ^ 2) / (1232 * u)) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
        · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnn)
    _ = ENNReal.ofReal (3 * rho / 154 * u ^ 2) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le, inner_integral u hu0]
        have := rho_pos
        nlinarith [mul_pos this hu0]

lemma volume_W : volume W ≤ ENNReal.ofReal (rho / 154) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_W]
  calc ∫⁻ u, volume (Prod.mk u ⁻¹' W)
      ≤ ∫⁻ u, (Ioc (0:ℝ) 1).indicator (fun u => ENNReal.ofReal (3 * rho / 154 * u ^ 2)) u :=
        lintegral_mono slice_le
    _ = ∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal (3 * rho / 154 * u ^ 2) :=
        lintegral_indicator measurableSet_Ioc _
    _ = ENNReal.ofReal (∫ u in Ioc (0:ℝ) 1, 3 * rho / 154 * u ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · exact Filter.Eventually.of_forall (fun u => by have := rho_pos; positivity)
    _ = ENNReal.ofReal (rho / 154) := by
        rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
          integral_pow]
        congr 1; ring

/-- One of the eight pieces of the pair event, for an orthonormal pair `g₁, g₂`. -/
def P (g₁ g₂ : E) : Set E :=
  {p | 0 < ⟪p, g₁⟫_ℝ ∧ 0 ≤ ⟪p, g₂⟫_ℝ ∧ ⟪p, g₂⟫_ℝ < ⟪p, g₁⟫_ℝ ∧
    607 * ‖p‖ ^ 2 < 625 * (⟪p, g₁⟫_ℝ - ⟪p, g₂⟫_ℝ) ^ 2}

lemma volume_P (g₁ g₂ : E) (h₁ : ‖g₁‖ = 1) (h₂ : ‖g₂‖ = 1) (h₁₂ : ⟪g₁, g₂⟫_ℝ = 0) :
    volume (P g₁ g₂ ∩ Metric.ball 0 1) ≤ ENNReal.ofReal (rho / 154) := by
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
  calc volume (P g₁ g₂ ∩ Metric.ball 0 1) ≤ volume (Φ ⁻¹' W) := by
        apply measure_mono
        rintro p ⟨⟨hp1, hp2, hp3, hp4⟩, hp⟩
        have hn : ‖p‖ ^ 2 = ⟪b 0, p⟫_ℝ ^ 2 + ⟪b 1, p⟫_ℝ ^ 2 + ⟪b 2, p⟫_ℝ ^ 2 := by
          have := b.sum_sq_norm_inner_right p
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at this
          exact this.symm
        have hlt : ‖p‖ < 1 := by simpa using hp
        have hn1 : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
        subst hb0; subst hb2
        have c0 : ⟪p, b 0⟫_ℝ = ⟪b 0, p⟫_ℝ := real_inner_comm _ _
        have c2 : ⟪p, b 2⟫_ℝ = ⟪b 2, p⟫_ℝ := real_inner_comm _ _
        simp only [c0, c2] at hp1 hp2 hp3 hp4
        simp only [W, mem_preimage, mem_ofPred_eq, Φ]
        set U := ⟪b 0, p⟫_ℝ
        set Z := ⟪b 1, p⟫_ℝ
        set V := ⟪b 2, p⟫_ℝ
        have hUV : V ^ 2 ≤ U * V := by nlinarith
        refine ⟨hp1, ?_, ?_, hp2, ?_⟩
        · nlinarith [sq_nonneg Z, sq_nonneg V]
        · nlinarith [mul_nonneg hp1.le hp2]
        · nlinarith
    _ = volume W := hΦ.measure_preimage measurableSet_W.nullMeasurableSet
    _ ≤ _ := volume_W

lemma norm_one_of_inner {x : E} (h : ⟪x, x⟫_ℝ = 1) : ‖x‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, h, Real.sqrt_one]

/-- The set of the third kind of event. -/
def Sset (a b : E) : Set E :=
  {u : E | t0 * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2 ∧ ⟪u, a⟫_ℝ ^ 2 ≤ ⟪u, b⟫_ℝ ^ 2}

lemma measure_S_half (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    ballMeasure (Sset a b) ≤ ENNReal.ofReal (Q0 / 2) := by
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  set s : ℝ := (Real.sqrt 2)⁻¹ with hs
  have hss : s * s = 1 / 2 := by
    rw [hs, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs0 : 0 < s := by rw [hs]; positivity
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
  have hsub : Sset a b ∩ Metric.ball 0 1 ⊆
      (P e₁ (-e₂) ∩ Metric.ball 0 1) ∪ (P e₂ (-e₁) ∩ Metric.ball 0 1) ∪
      (P (-e₂) e₁ ∩ Metric.ball 0 1) ∪ (P (-e₁) e₂ ∩ Metric.ball 0 1) := by
    rintro p ⟨⟨hp1, hp2⟩, hp⟩
    have hU : ⟪p, e₁⟫_ℝ = s * (⟪p, a⟫_ℝ + ⟪p, b⟫_ℝ) := by
      simp only [he₁, inner_smul_right, inner_add_right]
    have hW : ⟪p, e₂⟫_ℝ = s * (⟪p, a⟫_ℝ - ⟪p, b⟫_ℝ) := by
      simp only [he₂, inner_smul_right, inner_sub_right]
    simp only [P, mem_union, mem_inter_iff, mem_ofPred_eq, inner_neg_right, hp, and_true]
    set α := ⟪p, a⟫_ℝ
    set β := ⟪p, b⟫_ℝ
    set U := ⟪p, e₁⟫_ℝ
    set V := ⟪p, e₂⟫_ℝ
    have hUV : U * V ≤ 0 := by
      have : U * V = (α ^ 2 - β ^ 2) / 2 := by rw [hU, hW]; linear_combination (α ^ 2 - β ^ 2) * hss
      rw [this]; linarith
    have hsum : (U + V) ^ 2 = 2 * α ^ 2 := by
      rw [hU, hW]; linear_combination 4 * α ^ 2 * hss
    have hq : 607 * ‖p‖ ^ 2 < 625 * (U + V) ^ 2 := by
      rw [hsum]; unfold t0 at hp1; linarith
    have hne : U + V ≠ 0 := by
      intro h; rw [h] at hq; nlinarith [sq_nonneg ‖p‖]
    have hq1 : 607 * ‖p‖ ^ 2 < 625 * (U - -V) ^ 2 := by rw [sub_neg_eq_add]; exact hq
    have hq2 : 607 * ‖p‖ ^ 2 < 625 * (V - -U) ^ 2 := by rw [sub_neg_eq_add, add_comm]; exact hq
    have hq3 : 607 * ‖p‖ ^ 2 < 625 * (-V - U) ^ 2 := by
      rw [show (-V - U) ^ 2 = (U + V) ^ 2 by ring]; exact hq
    have hq4 : 607 * ‖p‖ ^ 2 < 625 * (-U - V) ^ 2 := by
      rw [show (-U - V) ^ 2 = (U + V) ^ 2 by ring]; exact hq
    have hsign : (0 ≤ U ∧ V ≤ 0) ∨ (U ≤ 0 ∧ 0 ≤ V) := by
      rcases le_total 0 U with h1 | h1 <;> rcases le_total 0 V with h2 | h2
      · rcases eq_or_lt_of_le h1 with h | h
        · exact Or.inr ⟨h.symm.le, h2⟩
        · exact Or.inl ⟨h1, le_of_not_gt fun h' => absurd (mul_pos h h') (not_lt.2 hUV)⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · rcases eq_or_lt_of_le h1 with h | h
        · exact Or.inl ⟨h.ge, h2⟩
        · exact Or.inr ⟨h1, le_of_not_gt fun h' =>
            absurd (mul_pos_of_neg_of_neg h h') (not_lt.2 hUV)⟩
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (Or.inr ⟨by linarith, h1, by linarith, hq3⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith, by linarith, hq1⟩))
    · exact Or.inr ⟨by linarith, h2, by linarith, hq4⟩
    · exact Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith, by linarith, hq2⟩))
  have v1 := volume_P e₁ (-e₂) n1 (by rw [norm_neg]; exact n2) (by rw [inner_neg_right, o12, neg_zero])
  have v2 := volume_P e₂ (-e₁) n2 (by rw [norm_neg]; exact n1) (by rw [inner_neg_right, o21, neg_zero])
  have v3 := volume_P (-e₂) e₁ (by rw [norm_neg]; exact n2) n1 (by rw [inner_neg_left, o21, neg_zero])
  have v4 := volume_P (-e₁) e₂ (by rw [norm_neg]; exact n1) n2 (by rw [inner_neg_left, o12, neg_zero])
  have hr : 0 ≤ rho / 154 := by have := rho_pos; positivity
  unfold ballMeasure
  rw [Measure.restrict_apply' measurableSet_ball]
  calc volume (Sset a b ∩ Metric.ball 0 1) ≤ _ := measure_mono hsub
    _ ≤ ENNReal.ofReal (rho / 154) + ENNReal.ofReal (rho / 154) + ENNReal.ofReal (rho / 154)
          + ENNReal.ofReal (rho / 154) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ v4)
        refine (measure_union_le _ _).trans (add_le_add ?_ v3)
        exact (measure_union_le _ _).trans (add_le_add v1 v2)
    _ = ENNReal.ofReal (Q0 / 2) := by
        rw [← ENNReal.ofReal_add hr hr, ← ENNReal.ofReal_add (by linarith) hr,
          ← ENNReal.ofReal_add (by linarith) hr]
        congr 1; unfold Q0 rho; ring

theorem measure_S (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    2 * ballMeasure {u : E | t0 * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2 ∧ ⟪u, a⟫_ℝ ^ 2 ≤ ⟪u, b⟫_ℝ ^ 2}
      ≤ ENNReal.ofReal Q0 := by
  have h := measure_S_half a b ha hb hab
  have hQ : 0 ≤ Q0 / 2 := by unfold Q0; positivity
  calc 2 * ballMeasure (Sset a b) ≤ 2 * ENNReal.ofReal (Q0 / 2) := by gcongr
    _ = ENNReal.ofReal Q0 := by
        rw [two_mul, ← ENNReal.ofReal_add hQ hQ]; congr 1; ring

theorem measure_Q (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    ballMeasure {u : E | t0 * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2 ∧ t0 * ‖u‖ ^ 2 < ⟪u, b⟫_ℝ ^ 2}
      ≤ ENNReal.ofReal Q0 := by
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  have h1 := measure_S_half a b ha hb hab
  have h2 := measure_S_half b a hb ha hba
  have hQ : 0 ≤ Q0 / 2 := by unfold Q0; positivity
  have hsub : {u : E | t0 * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2 ∧ t0 * ‖u‖ ^ 2 < ⟪u, b⟫_ℝ ^ 2}
      ⊆ Sset a b ∪ Sset b a := by
    rintro u ⟨h1, h2⟩
    rcases le_total (⟪u, a⟫_ℝ ^ 2) (⟪u, b⟫_ℝ ^ 2) with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h2, h⟩
  calc _ ≤ ballMeasure (Sset a b ∪ Sset b a) := measure_mono hsub
    _ ≤ ENNReal.ofReal (Q0 / 2) + ENNReal.ofReal (Q0 / 2) :=
        (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = ENNReal.ofReal Q0 := by rw [← ENNReal.ofReal_add hQ hQ]; congr 1; ring

end TenBases

