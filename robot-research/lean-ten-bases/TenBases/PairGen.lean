import TenBases.PairBound

/-!
Sharper, parametrised upper bound for the pair events: the cone piece is cut into zones
`A u ≤ |z| ≤ B u`, and in each zone the ball is replaced by the slab `u < h`,
`h² (1 + A²) ≥ 1`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace TenBases

variable {τ c A B h : ℝ}

/-- A zone of the cone piece, in coordinates `(u, (z, w))`, cut at `u < h`. -/
def Wz (τ c A B h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | 0 < x.1 ∧ x.1 < h ∧ A * x.1 ≤ x.2.1 ∧ x.2.1 ≤ B * x.1 ∧ 0 ≤ x.2.2 ∧
    x.2.2 * (c * x.1) ≤ (1 - τ) * x.1 ^ 2 - τ * x.2.1 ^ 2}

lemma measurableSet_Wz : MeasurableSet (Wz τ c A B h) := by
  unfold Wz
  simp only [Set.ofPred_and]
  refine (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))))))

/-- `∫_A^B ((1-τ) - τ ζ²) dζ`. -/
noncomputable def zoneK (τ A B : ℝ) : ℝ := (1 - τ) * (B - A) - τ * (B ^ 3 - A ^ 3) / 3

/-- The volume bound for a zone. -/
noncomputable def zoneBound (τ c A B h : ℝ) : ℝ := h ^ 3 / (3 * c) * zoneK τ A B

lemma zoneK_nonneg (hτ : 0 ≤ τ) (hAB : A ≤ B) (hA : τ * A ^ 2 ≤ 1 - τ) (hB : τ * B ^ 2 ≤ 1 - τ) :
    0 ≤ zoneK τ A B := by
  have e : zoneK τ A B = (B - A) * ((1 - τ) - τ * (A ^ 2 + A * B + B ^ 2) / 3) := by
    unfold zoneK; ring
  rw [e]
  apply mul_nonneg (by linarith)
  have : τ * (A * B) ≤ τ * ((A ^ 2 + B ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A - B)]) hτ
  nlinarith

lemma inner_integral_gen (u : ℝ) (hu : 0 < u) (hc : 0 < c) :
    ∫ z in (A * u)..(B * u), ((1 - τ) * u ^ 2 - τ * z ^ 2) / (c * u)
      = u ^ 2 / c * zoneK τ A B := by
  have h : (fun z : ℝ => ((1 - τ) * u ^ 2 - τ * z ^ 2) / (c * u))
      = fun z => (1 - τ) * u ^ 2 / (c * u) - τ / (c * u) * z ^ 2 := by
    funext z; ring
  rw [h, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
  have hu' : u ≠ 0 := hu.ne'
  have hc' : c ≠ 0 := hc.ne'
  simp only [smul_eq_mul, zoneK]
  field_simp
  ring

lemma slice_le_gen (hc : 0 < c) (hτ : 0 ≤ τ) (hAB : A ≤ B) (hA : τ * A ^ 2 ≤ 1 - τ)
    (hB : τ * B ^ 2 ≤ 1 - τ) (u : ℝ) :
    (volume : Measure (ℝ × ℝ)) (Prod.mk u ⁻¹' Wz τ c A B h)
      ≤ (Ioc (0:ℝ) h).indicator (fun u => ENNReal.ofReal (u ^ 2 / c * zoneK τ A B)) u := by
  by_cases hu : 0 < u ∧ u < h
  swap
  · have : Prod.mk u ⁻¹' Wz τ c A B h = ∅ := by
      ext x; simp only [Wz, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hu ⟨h.1, h.2.1⟩
    simp [this]
  obtain ⟨hu0, hu1⟩ := hu
  rw [indicator_of_mem (by exact ⟨hu0, hu1.le⟩)]
  have hm : MeasurableSet (Prod.mk u ⁻¹' Wz τ c A B h) := measurable_prodMk_left measurableSet_Wz
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hABu : A * u ≤ B * u := mul_le_mul_of_nonneg_right hAB hu0.le
  have hnn : ∀ z ∈ Icc (A * u) (B * u), 0 ≤ ((1 - τ) * u ^ 2 - τ * z ^ 2) / (c * u) := by
    intro z hz
    apply div_nonneg _ (by positivity)
    have hz2 : z ^ 2 ≤ (A * u) ^ 2 ∨ z ^ 2 ≤ (B * u) ^ 2 := by
      rcases le_total 0 z with h0 | h0
      · exact Or.inr (by nlinarith [hz.2])
      · exact Or.inl (by nlinarith [hz.1])
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    rcases hz2 with h1 | h1
    · have := mul_le_mul_of_nonneg_left h1 hτ
      nlinarith [mul_le_mul_of_nonneg_right hA hu2]
    · have := mul_le_mul_of_nonneg_left h1 hτ
      nlinarith [mul_le_mul_of_nonneg_right hB hu2]
  calc ∫⁻ z, volume (Prod.mk z ⁻¹' (Prod.mk u ⁻¹' Wz τ c A B h))
      ≤ ∫⁻ z, (Icc (A * u) (B * u)).indicator
          (fun z => ENNReal.ofReal (((1 - τ) * u ^ 2 - τ * z ^ 2) / (c * u))) z := by
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ Icc (A * u) (B * u)
        · rw [indicator_of_mem hz]
          have hsub : Prod.mk z ⁻¹' (Prod.mk u ⁻¹' Wz τ c A B h)
              ⊆ Icc 0 (((1 - τ) * u ^ 2 - τ * z ^ 2) / (c * u)) := by
            intro w hw
            simp only [Wz, mem_preimage, mem_ofPred_eq] at hw
            refine ⟨hw.2.2.2.2.1, ?_⟩
            rw [le_div_iff₀ (by positivity)]
            exact hw.2.2.2.2.2
          calc volume (Prod.mk z ⁻¹' (Prod.mk u ⁻¹' Wz τ c A B h))
              ≤ volume (Icc 0 (((1 - τ) * u ^ 2 - τ * z ^ 2) / (c * u))) := measure_mono hsub
            _ = _ := by rw [Real.volume_Icc, sub_zero]
        · have : Prod.mk z ⁻¹' (Prod.mk u ⁻¹' Wz τ c A B h) = ∅ := by
            ext x; simp only [Wz, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro h; exact hz ⟨h.2.2.1, h.2.2.2.1⟩
          simp [this]
    _ = ∫⁻ z in Icc (A * u) (B * u),
          ENNReal.ofReal (((1 - τ) * u ^ 2 - τ * z ^ 2) / (c * u)) :=
        lintegral_indicator measurableSet_Icc _
    _ = ENNReal.ofReal (∫ z in Icc (A * u) (B * u),
          ((1 - τ) * u ^ 2 - τ * z ^ 2) / (c * u)) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
        · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnn)
    _ = ENNReal.ofReal (u ^ 2 / c * zoneK τ A B) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hABu,
          inner_integral_gen u hu0 hc]

lemma volume_Wz (hc : 0 < c) (hh : 0 < h) (hτ : 0 ≤ τ) (hAB : A ≤ B) (hA : τ * A ^ 2 ≤ 1 - τ)
    (hB : τ * B ^ 2 ≤ 1 - τ) :
    volume (Wz τ c A B h) ≤ ENNReal.ofReal (zoneBound τ c A B h) := by
  have hK := zoneK_nonneg hτ hAB hA hB
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_Wz]
  calc ∫⁻ u, volume (Prod.mk u ⁻¹' Wz τ c A B h)
      ≤ ∫⁻ u, (Ioc (0:ℝ) h).indicator (fun u => ENNReal.ofReal (u ^ 2 / c * zoneK τ A B)) u :=
        lintegral_mono (slice_le_gen hc hτ hAB hA hB)
    _ = ∫⁻ u in Ioc (0:ℝ) h, ENNReal.ofReal (u ^ 2 / c * zoneK τ A B) :=
        lintegral_indicator measurableSet_Ioc _
    _ = ENNReal.ofReal (∫ u in Ioc (0:ℝ) h, u ^ 2 / c * zoneK τ A B) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · exact Filter.Eventually.of_forall (fun u => by positivity)
    _ = ENNReal.ofReal (zoneBound τ c A B h) := by
        have e : (fun u : ℝ => u ^ 2 / c * zoneK τ A B) = fun u => (zoneK τ A B / c) * u ^ 2 := by
          funext u; ring
        rw [← intervalIntegral.integral_of_le hh.le, e, intervalIntegral.integral_const_mul,
          integral_pow]
        congr 1; unfold zoneBound; field_simp; ring

/-- The part `A u ≤ |z|` of the cone piece in the ball. -/
def Wfull (τ c A : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | 0 < x.1 ∧ x.1 ^ 2 + x.2.1 ^ 2 < 1 ∧ A * x.1 ≤ |x.2.1| ∧ 0 ≤ x.2.2 ∧
    x.2.2 * (c * x.1) < (1 - τ) * x.1 ^ 2 - τ * x.2.1 ^ 2}

lemma measurableSet_Wfull : MeasurableSet (Wfull τ c A) := by
  unfold Wfull
  simp only [Set.ofPred_and]
  refine (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop)))))

lemma Wfull_step (hA : 0 ≤ A) (hh : 0 < h) (hhA : 1 ≤ h ^ 2 * (1 + A ^ 2)) :
    Wfull τ c A ⊆ Wz τ c A B h ∪ Wz τ c (-B) (-A) h ∪ Wfull τ c B := by
  rintro ⟨u, z, w⟩ ⟨h1, h2, h3, h4, h5⟩
  simp only at h1 h2 h3 h4 h5
  by_cases hB : B * u ≤ |z|
  · exact Or.inr ⟨h1, h2, hB, h4, h5⟩
  · left
    have hB' : |z| < B * u := not_le.mp hB
    have hz2 : (A * u) ^ 2 ≤ z ^ 2 := by
      rw [← sq_abs z]; exact pow_le_pow_left₀ (by positivity) h3 2
    have huh : u < h := by
      by_contra hcon
      have : h ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hh.le (not_lt.mp hcon) 2
      nlinarith [sq_nonneg A, mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 1 + A ^ 2)]
    rcases le_total 0 z with h0 | h0
    · rw [abs_of_nonneg h0] at h3 hB'
      exact Or.inl ⟨h1, huh, h3, hB'.le, h4, h5.le⟩
    · rw [abs_of_nonpos h0] at h3 hB'
      exact Or.inr ⟨h1, huh, by simp only; linarith, by simp only; linarith, h4, h5.le⟩

lemma Wfull_empty (hc : 0 < c) (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hlast : 1 - τ ≤ τ * B ^ 2) :
    Wfull τ c B = ∅ := by
  ext ⟨u, z, w⟩
  simp only [Wfull, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨h1, -, h3, h4, h5⟩
  have hz2 : (B * u) ^ 2 ≤ z ^ 2 := by
    rw [← sq_abs z]; exact pow_le_pow_left₀ (by positivity) h3 2
  have h6 : 0 ≤ w * (c * u) := by positivity
  have h7 := mul_le_mul_of_nonneg_left hz2 hτ
  have h8 := mul_le_mul_of_nonneg_right hlast (sq_nonneg u)
  nlinarith

/-- One step of the zone decomposition. -/
lemma volume_Wfull_step (hc : 0 < c) (hh : 0 < h) (hτ : 0 ≤ τ) (hA0 : 0 ≤ A) (hAB : A ≤ B)
    (hB : τ * B ^ 2 ≤ 1 - τ) (hhA : 1 ≤ h ^ 2 * (1 + A ^ 2)) (x : ℝ) (hx : 0 ≤ x)
    (hv : volume (Wfull τ c B) ≤ ENNReal.ofReal x) :
    volume (Wfull τ c A) ≤ ENNReal.ofReal (x + 2 * zoneBound τ c A B h) ∧
      0 ≤ x + 2 * zoneBound τ c A B h := by
  have hA : τ * A ^ 2 ≤ 1 - τ := by
    have : A ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hA0 hAB 2
    nlinarith [mul_le_mul_of_nonneg_left this hτ]
  have hK := zoneK_nonneg hτ hAB hA hB
  have hZ : 0 ≤ zoneBound τ c A B h := by unfold zoneBound; positivity
  have e : zoneBound τ c (-B) (-A) h = zoneBound τ c A B h := by
    unfold zoneBound zoneK; ring
  have v1 := volume_Wz (h := h) hc hh hτ hAB hA hB
  have v2 := volume_Wz (τ := τ) (A := -B) (B := -A) (h := h) hc hh hτ (by linarith)
    (by rw [neg_sq]; exact hB) (by rw [neg_sq]; exact hA)
  rw [e] at v2
  refine ⟨?_, by linarith⟩
  calc volume (Wfull τ c A) ≤ _ := measure_mono (Wfull_step (B := B) hA0 hh hhA)
    _ ≤ ENNReal.ofReal (zoneBound τ c A B h) + ENNReal.ofReal (zoneBound τ c A B h)
          + ENNReal.ofReal x :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add v1 v2)) hv)
    _ = ENNReal.ofReal (x + 2 * zoneBound τ c A B h) := by
        rw [← ENNReal.ofReal_add hZ hZ, ← ENNReal.ofReal_add (by linarith) hx]
        congr 1; ring

/-- One of the eight pieces of the pair event, for an orthonormal pair `g₁, g₂`
and `τ = 2t`. -/
def Pg (τ : ℝ) (g₁ g₂ : E) : Set E :=
  {p | 0 < ⟪p, g₁⟫_ℝ ∧ 0 ≤ ⟪p, g₂⟫_ℝ ∧ ⟪p, g₂⟫_ℝ < ⟪p, g₁⟫_ℝ ∧
    τ * ‖p‖ ^ 2 < (⟪p, g₁⟫_ℝ - ⟪p, g₂⟫_ℝ) ^ 2}

lemma volume_Pg (τ κ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : (1 - τ) - 2 * κ + (1 - τ) * κ ^ 2 ≤ 0)
    (g₁ g₂ : E) (h₁ : ‖g₁‖ = 1) (h₂ : ‖g₂‖ = 1) (h₁₂ : ⟪g₁, g₂⟫_ℝ = 0) :
    volume (Pg τ g₁ g₂ ∩ Metric.ball 0 1) ≤ volume (Wfull τ (2 - (1 - τ) * κ) 0) := by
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
  calc volume (Pg τ g₁ g₂ ∩ Metric.ball 0 1)
      ≤ volume (Φ ⁻¹' Wfull τ (2 - (1 - τ) * κ) 0) := by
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
        simp only [Wfull, mem_preimage, mem_ofPred_eq, Φ]
        set U := ⟪b 0, p⟫_ℝ
        set Z := ⟪b 1, p⟫_ℝ
        set V := ⟪b 2, p⟫_ℝ
        rw [hn] at hp4 hn1
        -- τ Z² < δ U² - 2UV + δ V²
        have hUV0 : 0 ≤ U * V := mul_nonneg hp1.le hp2
        have hZ0 : 0 ≤ τ * Z ^ 2 := by positivity
        have hVκ : V ≤ κ * U := by
          by_contra hcon
          have hcon' : κ * U < V := not_le.mp hcon
          have e1 : 0 ≤ (V - κ * U) * (U - V) := mul_nonneg (by linarith) (by linarith)
          have e2 : 0 ≤ (2 - (1 - τ) * (1 + κ)) := by nlinarith
          have e3 : 0 ≤ (2 - (1 - τ) * (1 + κ)) * (U * (V - κ * U)) :=
            mul_nonneg e2 (mul_nonneg hp1.le (by linarith))
          have e4 : ((1 - τ) - 2 * κ + (1 - τ) * κ ^ 2) * U ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hκ (sq_nonneg U)
          have e5 : 0 ≤ (1 - τ) * ((V - κ * U) * (U - V)) := mul_nonneg (by linarith) e1
          nlinarith
        have hVV : (1 - τ) * V ^ 2 ≤ (1 - τ) * κ * (U * V) := by
          have : V * V ≤ κ * U * V := mul_le_mul_of_nonneg_right hVκ hp2
          nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ 1 - τ)]
        refine ⟨hp1, ?_, by simp, hp2, ?_⟩
        · nlinarith [sq_nonneg V]
        · nlinarith
    _ = volume (Wfull τ (2 - (1 - τ) * κ) 0) :=
        hΦ.measure_preimage measurableSet_Wfull.nullMeasurableSet

/-- The set of the third kind of event, threshold `t`. -/
def SsetG (t : ℝ) (a b : E) : Set E :=
  {u : E | t * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2 ∧ ⟪u, a⟫_ℝ ^ 2 ≤ ⟪u, b⟫_ℝ ^ 2}

lemma measure_S_half_gen (t κ : ℝ) (ht0 : 0 < t) (ht1 : 2 * t < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : (1 - 2 * t) - 2 * κ + (1 - 2 * t) * κ ^ 2 ≤ 0)
    (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    ballMeasure (SsetG t a b) ≤ 4 * volume (Wfull (2 * t) (2 - (1 - 2 * t) * κ) 0) := by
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
  have hsub : SsetG t a b ∩ Metric.ball 0 1 ⊆
      (Pg (2 * t) e₁ (-e₂) ∩ Metric.ball 0 1) ∪ (Pg (2 * t) e₂ (-e₁) ∩ Metric.ball 0 1) ∪
      (Pg (2 * t) (-e₂) e₁ ∩ Metric.ball 0 1) ∪ (Pg (2 * t) (-e₁) e₂ ∩ Metric.ball 0 1) := by
    rintro p ⟨⟨hp1, hp2⟩, hp⟩
    have hU : ⟪p, e₁⟫_ℝ = s * (⟪p, a⟫_ℝ + ⟪p, b⟫_ℝ) := by
      simp only [he₁, inner_smul_right, inner_add_right]
    have hW : ⟪p, e₂⟫_ℝ = s * (⟪p, a⟫_ℝ - ⟪p, b⟫_ℝ) := by
      simp only [he₂, inner_smul_right, inner_sub_right]
    simp only [Pg, mem_union, mem_inter_iff, mem_ofPred_eq, inner_neg_right, hp, and_true]
    set α := ⟪p, a⟫_ℝ
    set β := ⟪p, b⟫_ℝ
    set U := ⟪p, e₁⟫_ℝ
    set V := ⟪p, e₂⟫_ℝ
    have hUV : U * V ≤ 0 := by
      have : U * V = (α ^ 2 - β ^ 2) / 2 := by rw [hU, hW]; linear_combination (α ^ 2 - β ^ 2) * hss
      rw [this]; linarith
    have hsum : (U + V) ^ 2 = 2 * α ^ 2 := by
      rw [hU, hW]; linear_combination 4 * α ^ 2 * hss
    have hq : 2 * t * ‖p‖ ^ 2 < (U + V) ^ 2 := by
      rw [hsum]; linarith
    have hne : U + V ≠ 0 := by
      intro h; rw [h] at hq; nlinarith [sq_nonneg ‖p‖]
    have hq1 : 2 * t * ‖p‖ ^ 2 < (U - -V) ^ 2 := by rw [sub_neg_eq_add]; exact hq
    have hq2 : 2 * t * ‖p‖ ^ 2 < (V - -U) ^ 2 := by rw [sub_neg_eq_add, add_comm]; exact hq
    have hq3 : 2 * t * ‖p‖ ^ 2 < (-V - U) ^ 2 := by
      rw [show (-V - U) ^ 2 = (U + V) ^ 2 by ring]; exact hq
    have hq4 : 2 * t * ‖p‖ ^ 2 < (-U - V) ^ 2 := by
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
  have hτ0 : 0 < 2 * t := by linarith
  have v1 := volume_Pg (2 * t) κ hτ0 ht1 hκ0 hκ1 hκ e₁ (-e₂) n1 (by rw [norm_neg]; exact n2)
    (by rw [inner_neg_right, o12, neg_zero])
  have v2 := volume_Pg (2 * t) κ hτ0 ht1 hκ0 hκ1 hκ e₂ (-e₁) n2 (by rw [norm_neg]; exact n1)
    (by rw [inner_neg_right, o21, neg_zero])
  have v3 := volume_Pg (2 * t) κ hτ0 ht1 hκ0 hκ1 hκ (-e₂) e₁ (by rw [norm_neg]; exact n2) n1
    (by rw [inner_neg_left, o21, neg_zero])
  have v4 := volume_Pg (2 * t) κ hτ0 ht1 hκ0 hκ1 hκ (-e₁) e₂ (by rw [norm_neg]; exact n1) n2
    (by rw [inner_neg_left, o12, neg_zero])
  unfold ballMeasure
  rw [Measure.restrict_apply' measurableSet_ball]
  calc volume (SsetG t a b ∩ Metric.ball 0 1) ≤ _ := measure_mono hsub
    _ ≤ volume (Wfull (2 * t) (2 - (1 - 2 * t) * κ) 0) + volume (Wfull (2 * t) (2 - (1 - 2 * t) * κ) 0)
          + volume (Wfull (2 * t) (2 - (1 - 2 * t) * κ) 0)
          + volume (Wfull (2 * t) (2 - (1 - 2 * t) * κ) 0) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ v4)
        refine (measure_union_le _ _).trans (add_le_add ?_ v3)
        exact (measure_union_le _ _).trans (add_le_add v1 v2)
    _ = 4 * volume (Wfull (2 * t) (2 - (1 - 2 * t) * κ) 0) := by ring

/-- The pair bounds at threshold `t`, given a bound `x` for the volume of the coordinate
region `Wfull`: both `μ{x_a > t, x_b > t}` and `2 μ{x_b ≥ x_a > t}` are at most `8 x`. -/
theorem pair_bounds_gen (t κ x : ℝ) (ht0 : 0 < t) (ht1 : 2 * t < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : (1 - 2 * t) - 2 * κ + (1 - 2 * t) * κ ^ 2 ≤ 0) (hx : 0 ≤ x)
    (hv : volume (Wfull (2 * t) (2 - (1 - 2 * t) * κ) 0) ≤ ENNReal.ofReal x)
    (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    ballMeasure {u : E | t * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2 ∧ t * ‖u‖ ^ 2 < ⟪u, b⟫_ℝ ^ 2}
        ≤ ENNReal.ofReal (8 * x) ∧
    2 * ballMeasure {u : E | t * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2 ∧ ⟪u, a⟫_ℝ ^ 2 ≤ ⟪u, b⟫_ℝ ^ 2}
        ≤ ENNReal.ofReal (8 * x) := by
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  have h1 := (measure_S_half_gen t κ ht0 ht1 hκ0 hκ1 hκ a b ha hb hab).trans
    (mul_le_mul_right hv 4)
  have h2 := (measure_S_half_gen t κ ht0 ht1 hκ0 hκ1 hκ b a hb ha hba).trans
    (mul_le_mul_right hv 4)
  have e4 : (4 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (4 * x) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [e4] at h1 h2
  have h4x : 0 ≤ 4 * x := by linarith
  have e8 : ENNReal.ofReal (4 * x) + ENNReal.ofReal (4 * x) = ENNReal.ofReal (8 * x) := by
    rw [← ENNReal.ofReal_add h4x h4x]; congr 1; ring
  constructor
  · have hsub : {u : E | t * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2 ∧ t * ‖u‖ ^ 2 < ⟪u, b⟫_ℝ ^ 2}
        ⊆ SsetG t a b ∪ SsetG t b a := by
      rintro u ⟨h1, h2⟩
      rcases le_total (⟪u, a⟫_ℝ ^ 2) (⟪u, b⟫_ℝ ^ 2) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h2, h⟩
    calc _ ≤ ballMeasure (SsetG t a b ∪ SsetG t b a) := measure_mono hsub
      _ ≤ ENNReal.ofReal (4 * x) + ENNReal.ofReal (4 * x) :=
          (measure_union_le _ _).trans (add_le_add h1 h2)
      _ = _ := e8
  · calc 2 * ballMeasure (SsetG t a b) ≤ 2 * ENNReal.ofReal (4 * x) := by gcongr
      _ = _ := by rw [two_mul, e8]

end TenBases
