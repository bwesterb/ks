import Independent.Statement

/-!
# Height and azimuth

`a, b, c` an orthonormal frame.  For a uniformly random direction with `⟪p,a⟫ > 0` the height `⟪p,a⟫/‖p‖` and the
azimuth about `a` are independent and uniform (Archimedes): `sh_cyl`.  `sh_between`: a set between two
curves has at most the share `(1/4π) ∫ width`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Independent

open TriangleRules (E)
open StarBases Polygon CapRule
open TenBases (ballMeasure)

/-- The height of `p` along `a`. -/
noncomputable def ht (a p : E) : ℝ := ⟪p, a⟫_ℝ / ‖p‖

/-- The azimuth of `p` about the axis orthogonal to `b`, `c`. -/
noncomputable def an (b c p : E) : ℝ := Complex.arg ⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩

lemma measurable_mk : Measurable fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) := by
  have : (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) = fun q => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by
    funext q; apply Complex.ext <;> simp
  rw [this]; fun_prop

lemma measurable_ht (a : E) : Measurable (ht a) := by unfold ht; fun_prop

lemma measurable_an (b c : E) : Measurable (an b c) :=
  Complex.measurable_arg.comp (measurable_mk.comp (f := fun p : E => (⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ)) (by fun_prop))

/-- The law of the height. -/
lemma sh_ht {a : E} (ha : ‖a‖ = 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    sh {p | 0 < ⟪p, a⟫_ℝ ∧ t < ht a p} = (1 - t) / 2 := by
  have a0 : a ≠ 0 := by rintro rfl; simp at ha
  have e : ∀ p : E, 0 < ⟪p, a⟫_ℝ → (t < ht a p ↔ t ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2) := by
    intro p hp
    have np : 0 < ‖p‖ := norm_pos_iff.2 (by rintro rfl; simp at hp)
    unfold ht
    rw [lt_div_iff₀ np, ← mul_pow, pow_lt_pow_iff_left₀ (by positivity) hp.le two_ne_zero]
  rcases h0.eq_or_lt with h0 | h0
  · subst h0
    have : {p : E | 0 < ⟪p, a⟫_ℝ ∧ 0 < ht a p} = {p | 0 < ⟪p, a⟫_ℝ} := by
      ext p; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      intro hp
      exact div_pos hp (norm_pos_iff.2 (by rintro rfl; simp at hp))
    rw [this]
    linarith [sh_pos a0, sh_half a]
  rcases h1.eq_or_lt with h1 | h1
  · subst h1
    have : {p : E | 0 < ⟪p, a⟫_ℝ ∧ 1 < ht a p} = ∅ := by
      ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hp, h⟩
      rw [e p hp] at h
      have := real_inner_le_norm p a
      rw [ha, mul_one] at this
      nlinarith
    rw [this]; simp [sh]
  set S := {p : E | 0 < ⟪p, a⟫_ℝ ∧ t < ht a p} with hS
  have mS : MeasurableSet S := (measurable_side a).inter (measurableSet_lt measurable_const (measurable_ht a))
  have m : MeasurableSet {p : E | -p ∈ S} := measurable_neg mS
  have hc := sh_cone (t ^ 2) (by positivity) (by nlinarith) a ha
  have u : {p : E | t ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2} = S ∪ {p | -p ∈ S} := by
    ext p
    simp only [hS, mem_union, mem_ofPred_eq]
    constructor
    · intro h
      rcases lt_trichotomy ⟪p, a⟫_ℝ 0 with h' | h' | h'
      · have q : 0 < ⟪-p, a⟫_ℝ := by rw [inner_neg_left]; linarith
        exact Or.inr ⟨q, (e _ q).2 (by rwa [norm_neg, inner_neg_left, neg_sq])⟩
      · rw [h'] at h; nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖p‖)]
      · exact Or.inl ⟨h', (e p h').2 h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact (e p h1).1 h2
      · have := (e _ h1).1 h2; rwa [norm_neg, inner_neg_left, neg_sq] at this
  have d : Disjoint S {p | -p ∈ S} := disjoint_left.2 fun p h h' => by
    have := h'.1; rw [inner_neg_left] at this; linarith [h.1]
  rw [u, sh_union d m, sh_neg, Real.sqrt_sq h0.le] at hc
  linarith

lemma sh_eq {A : Set E} : ballMeasure A = ENNReal.ofReal (4 / 3 * Real.pi * sh A) := by
  have fin : ballMeasure A ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [TenBases.ballMeasure_univ]; exact ENNReal.ofReal_ne_top) (measure_mono (subset_univ A))
  unfold sh Measure.real
  rw [mul_div_cancel₀ _ ball_pos.ne', ENNReal.ofReal_toReal fin]

lemma ball_ht {a : E} (ha : ‖a‖ = 1) {s : Set ℝ} (hs : MeasurableSet s) :
    ballMeasure {p | 0 < ⟪p, a⟫_ℝ ∧ ht a p ∈ s} =
      ENNReal.ofReal (2 / 3 * Real.pi) * volume (s ∩ Ioo 0 1) := by
  have hπ := Real.pi_pos
  have m0 := measurable_side a
  have ma := measurable_ht a
  let μ : Measure ℝ := (ballMeasure.restrict {p | 0 < ⟪p, a⟫_ℝ}).map (ht a)
  let ν : Measure ℝ := ENNReal.ofReal (2 / 3 * Real.pi) • volume.restrict (Ioo 0 1)
  have hμ : ∀ s, MeasurableSet s → μ s = ballMeasure {p | 0 < ⟪p, a⟫_ℝ ∧ ht a p ∈ s} := by
    intro s hs
    rw [Measure.map_apply ma hs, Measure.restrict_apply (ma hs)]
    congr 1; ext p; exact and_comm
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ _ MeasurableSet.univ, sh_eq]; exact ENNReal.ofReal_lt_top⟩
  have key : μ = ν := by
    refine Measure.ext_of_Iic μ ν fun t => ?_
    rw [hμ _ measurableSet_Iic, sh_eq]
    simp only [ν, Measure.smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply measurableSet_Iic]
    have a0 : a ≠ 0 := by rintro rfl; simp at ha
    rcases le_or_gt t 0 with h | h
    · have e1 : {p : E | 0 < ⟪p, a⟫_ℝ ∧ ht a p ∈ Iic t} = ∅ := by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, mem_Iic]
        rintro ⟨h1, h2⟩
        have : 0 < ht a p := div_pos h1 (norm_pos_iff.2 (by rintro rfl; simp at h1))
        linarith
      have e2 : Iic t ∩ Ioo (0:ℝ) 1 = ∅ := by
        ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, -⟩; linarith
      rw [e1, e2]; simp [sh]
    have full : sh {p : E | 0 < ⟪p, a⟫_ℝ} = 1 / 2 := le_antisymm (sh_half a) (sh_pos a0)
    have r : ∀ t' : ℝ, 0 ≤ t' → t' ≤ 1 → sh {p : E | 0 < ⟪p, a⟫_ℝ ∧ ht a p ∈ Iic t'} = t' / 2 := by
      intro t' h0 h1
      have mm : MeasurableSet {p : E | 0 < ⟪p, a⟫_ℝ ∧ t' < ht a p} :=
        m0.inter (measurableSet_lt measurable_const ma)
      have := sh_union (A := {p : E | 0 < ⟪p, a⟫_ℝ ∧ ht a p ∈ Iic t'}) (disjoint_left.2 fun p h h' =>
        absurd h'.2 (not_lt.2 h.2)) mm
      rw [sh_ht ha h0 h1, show {p : E | 0 < ⟪p, a⟫_ℝ ∧ ht a p ∈ Iic t'} ∪ {p | 0 < ⟪p, a⟫_ℝ ∧ t' < ht a p} =
        {p | 0 < ⟪p, a⟫_ℝ} by
          ext p; simp only [mem_union, mem_ofPred_eq, mem_Iic, ← and_or_left, le_or_gt, and_true], full] at this
      linarith
    rcases le_or_gt t 1 with h' | h'
    · rw [r t h.le h', ]
      have e2 : volume (Iic t ∩ Ioo (0:ℝ) 1) = ENNReal.ofReal t := by
        refine le_antisymm ?_ ?_
        · refine (measure_mono (t := Ioc 0 t) fun y hy => ⟨hy.2.1, hy.1⟩).trans ?_
          rw [Real.volume_Ioc, sub_zero]
        · refine le_trans ?_ (measure_mono (s := Ioo 0 t) fun y hy => ⟨hy.2.le, hy.1, by linarith [hy.2]⟩)
          rw [Real.volume_Ioo, sub_zero]
      rw [e2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have e1 : {p : E | 0 < ⟪p, a⟫_ℝ ∧ ht a p ∈ Iic t} = {p | 0 < ⟪p, a⟫_ℝ} := by
        ext p; simp only [mem_ofPred_eq, mem_Iic, and_iff_left_iff_imp]
        intro hp
        have := real_inner_le_norm p a
        rw [ha, mul_one] at this
        exact ((div_le_one (norm_pos_iff.2 (by rintro rfl; simp at hp))).2 this).trans h'.le
      have e2 : Iic t ∩ Ioo (0:ℝ) 1 = Ioo 0 1 := inter_eq_right.2 fun y hy => (hy.2.trans h').le
      rw [e1, e2, full, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
  rw [← hμ s hs, key]
  simp only [ν, Measure.smul_apply, smul_eq_mul]
  rw [Measure.restrict_apply hs]

/-- **Height and azimuth are independent and uniform.** -/
lemma ball_cyl {a b c : E} (h : Frame a b c) {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) :
    ballMeasure {p | 0 < ⟪p, a⟫_ℝ ∧ (ht a p, an b c p) ∈ P} =
      ENNReal.ofReal (1 / 3) * volume (P ∩ Ioo (0:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hπ := Real.pi_pos
  have m0 := measurable_side a
  have mm : Measurable fun p : E => (ht a p, an b c p) := (measurable_ht a).prodMk (measurable_an b c)
  let μ : Measure (ℝ × ℝ) := (ballMeasure.restrict {p | 0 < ⟪p, a⟫_ℝ}).map fun p => (ht a p, an b c p)
  have hμ : ∀ s, MeasurableSet s → μ s = ballMeasure {p | 0 < ⟪p, a⟫_ℝ ∧ (ht a p, an b c p) ∈ s} := by
    intro s hs
    rw [Measure.map_apply mm hs, Measure.restrict_apply (mm hs)]
    congr 1; ext p; exact and_comm
  -- the volume of a rectangle, up to a factor that depends only on the heights
  have rect : ∀ s, MeasurableSet s → ∃ N : ℝ≥0∞, ∀ t, MeasurableSet t →
      μ (s ×ˢ t) = N * volume (t ∩ Ioo (-Real.pi) Real.pi) := by
    intro s hs
    let B : ℝ → Set ℝ := fun x => {r | 0 < x ∧ x ^ 2 + r ^ 2 < 1 ∧ x / √(x ^ 2 + r ^ 2) ∈ s}
    refine ⟨∫⁻ x, ∫⁻ r in Ioi (0:ℝ), (B x).indicator (fun r => ENNReal.ofReal r) r, fun t ht' => ?_⟩
    let S : Set (ℝ × ℝ × ℝ) := {q | (0 < q.1 ∧ q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2) < 1 ∧
      q.1 / √(q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2)) ∈ s) ∧ Complex.arg ⟨q.2.1, q.2.2⟩ ∈ t}
    have mS : MeasurableSet S := by
      have m1 : MeasurableSet {q : ℝ × ℝ × ℝ | 0 < q.1} := measurableSet_lt (by fun_prop) (by fun_prop)
      have m2 : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2) < 1} :=
        measurableSet_lt (by fun_prop) (by fun_prop)
      have m3 : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 / √(q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2)) ∈ s} :=
        (show Measurable fun q : ℝ × ℝ × ℝ => q.1 / √(q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2)) by fun_prop) hs
      have m4 : MeasurableSet {q : ℝ × ℝ × ℝ | Complex.arg ⟨q.2.1, q.2.2⟩ ∈ t} :=
        (Complex.measurable_arg.comp (measurable_mk.comp measurable_snd)) ht'
      exact (m1.inter (m2.inter m3)).inter m4
    have mB : ∀ x, MeasurableSet (B x) := by
      intro x
      have m2 : MeasurableSet {r : ℝ | x ^ 2 + r ^ 2 < 1} := measurableSet_lt (by fun_prop) (by fun_prop)
      have m3 : MeasurableSet {r : ℝ | x / √(x ^ 2 + r ^ 2) ∈ s} :=
        (show Measurable fun r : ℝ => x / √(x ^ 2 + r ^ 2) by fun_prop) hs
      exact (MeasurableSet.const (0 < x)).inter (m2.inter m3)
    have e : μ (s ×ˢ t) = volume S := by
      rw [hμ _ (hs.prod ht'), ← (co_preserving h).measure_preimage mS.nullMeasurableSet, ballMeasure,
        Measure.restrict_apply' measurableSet_ball]
      congr 1; ext p
      have n1 : ⟪p, a⟫_ℝ ^ 2 + (⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2) = ‖p‖ ^ 2 := by rw [h.norm_sq p]; ring
      simp only [S, co, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, n1, Real.sqrt_sq (norm_nonneg p),
        mem_ball_zero_iff, sq_lt_one_iff₀ (norm_nonneg p), ht, an]
      tauto
    rw [e, Measure.volume_eq_prod, Measure.prod_apply mS, ← lintegral_mul_const']
    · congr 1; funext x
      refine polar_product (mB x) (ht'.inter measurableSet_Ioo) inter_subset_right (measurable_prodMk_left mS)
        fun r θ hr hθ => ?_
      have e1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
      have e2 : Complex.arg ⟨r * Real.cos θ, r * Real.sin θ⟩ = θ := by
        have := Complex.arg_mul_cos_add_sin_mul_I hr (θ := θ) ⟨hθ.1, hθ.2.le⟩
        conv_rhs => rw [← this]
        congr 1; apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      simp only [S, B, mem_preimage, mem_ofPred_eq, e1, e2, mem_inter_iff, hθ, and_true]
    · exact ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono (inter_subset_right (s := t) (t := Ioo (-Real.pi) Real.pi)))
  have : IsFiniteMeasure (ENNReal.ofReal (1 / 3) • volume.restrict (Ioo (0:ℝ) 1)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have key : (ENNReal.ofReal (1 / 3) • volume.restrict (Ioo (0:ℝ) 1)).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi)) = μ := by
    refine Measure.prod_eq fun s t hs ht' => ?_
    obtain ⟨N, hN⟩ := rect s hs
    have h1 := hN univ MeasurableSet.univ
    rw [hμ _ (hs.prod MeasurableSet.univ), univ_inter, Real.volume_Ioo] at h1
    simp only [mem_prod, mem_univ, and_true] at h1
    rw [ball_ht h.na hs, show Real.pi - -Real.pi = 2 * Real.pi by ring,
      show 2 / 3 * Real.pi = 1 / 3 * (2 * Real.pi) by ring, ENNReal.ofReal_mul (by norm_num), mul_right_comm] at h1
    have h2 := (ENNReal.mul_left_inj (by simp [hπ]) ENNReal.ofReal_ne_top).1 h1
    rw [hN t ht', ← h2, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.restrict_apply ht']
  rw [← hμ P hP, ← key, Measure.prod_smul_left, Measure.prod_restrict, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hP, ← Measure.volume_eq_prod]

/-- **Between two curves.**  A set of directions with `⟪p,a⟫ > 0`, heights in `[s, t] ⊆ [0, 1]` and azimuths
between `l` and `u` (functions of the height) has at most the share `(1/4π) ∫ w`, if `u - l ≤ w`, `w ≥ 0`. -/
lemma sh_between {a b c : E} (h : Frame a b c) {A : Set E} {l u w : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (ml : Measurable l) (mu : Measurable u) (cw : ContinuousOn w (Icc s t)) (w0 : ∀ y ∈ Icc s t, 0 ≤ w y)
    (hw : ∀ y ∈ Icc s t, u y - l y ≤ w y)
    (hA : ∀ p ∈ A, 0 < ⟪p, a⟫_ℝ ∧ ht a p ∈ Icc s t ∧ l (ht a p) ≤ an b c p ∧ an b c p ≤ u (ht a p)) :
    sh A ≤ 1 / (4 * Real.pi) * ∫ y in s..t, w y := by
  have hπ := Real.pi_pos
  let P : Set (ℝ × ℝ) := {q | q.1 ∈ Icc s t ∧ l q.1 ≤ q.2 ∧ q.2 ≤ u q.1}
  have mP : MeasurableSet P := by
    have m1 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Icc s t} := measurable_fst measurableSet_Icc
    have m2 : MeasurableSet {q : ℝ × ℝ | l q.1 ≤ q.2} := measurableSet_le (ml.comp measurable_fst) measurable_snd
    have m3 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ u q.1} := measurableSet_le measurable_snd (mu.comp measurable_fst)
    exact m1.inter (m2.inter m3)
  have i0 : 0 ≤ ∫ y in s..t, w y := intervalIntegral.integral_nonneg hst w0
  have v : volume P ≤ ENNReal.ofReal (∫ y in s..t, w y) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply mP, intervalIntegral.integral_of_le hst,
      ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal
        (cw.integrableOn_compact isCompact_Icc)
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall w0)),
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Icc s t
    · rw [indicator_of_mem hy]
      refine (measure_mono (t := Icc (l y) (u y)) fun z hz => hz.2).trans ?_
      rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (hw y hy)
    · rw [indicator_of_notMem hy]
      have : Prod.mk y ⁻¹' P = ∅ := by
        ext z; simp only [mem_empty_iff_false, iff_false]; exact fun hz => hy hz.1
      rw [this, measure_empty]
  have m : ballMeasure A ≤ ENNReal.ofReal (1 / 3 * ∫ y in s..t, w y) := by
    refine (measure_mono (t := {p | 0 < ⟪p, a⟫_ℝ ∧ (ht a p, an b c p) ∈ P}) fun p hp => ?_).trans ?_
    · obtain ⟨h1, h2, h3, h4⟩ := hA p hp
      exact ⟨h1, h2, h3, h4⟩
    · rw [ball_cyl h mP, ENNReal.ofReal_mul (by norm_num)]
      gcongr
      exact (measure_mono inter_subset_left).trans v
  have r : ballMeasure.real A ≤ 1 / 3 * ∫ y in s..t, w y :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) m
  unfold sh
  rw [div_le_iff₀ ball_pos]
  refine r.trans (le_of_eq ?_)
  field_simp

end Independent
