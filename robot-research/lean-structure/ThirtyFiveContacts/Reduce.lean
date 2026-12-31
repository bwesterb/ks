import ThirtyFiveContacts.Fold

/-! # Section 1 of the text: the clash probability in three scalar parameters -/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open Classical TriangleRules

namespace ThirtyFiveContacts
open Polygon (Frame)
open PatternRule (dir)

variable {x y z : E}

/-- A frame with azimuth `-ψ/6` of the second vector. -/
noncomputable def fr3 (x y z : E) (w : ℝ × ℝ × ℝ) : E × E :=
  (pnt x y z w.1 w.2.1, pnt (pnt x y z w.1 w.2.1) (ax2 x y z w.1 w.2.1) (ax3 y z w.2.1) (1 / 2) (-(w.2.2 / 6)))

lemma measurable_fr3 (x y z : E) : Measurable (fr3 x y z) := by unfold fr3 pnt ax2 ax3; fun_prop

lemma tests_fr3 (h : Frame x y z) {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) (Real.pi / 2)) (a b ψ : ℝ) :
    fr3 x y z (t, s, ψ) ∈ bw x y z a b ↔ Tests a b t s ψ := by
  obtain ⟨-, e2, e3⟩ := pnt_inner (frame_at h ht s) (1 / 2) (-(ψ / 6))
  have := tests_iff h ht hs (root (t := 1 / 2) ⟨by norm_num, by norm_num⟩).1 e2 e3 a b
  rw [show -(6 * -(ψ / 6)) = ψ by ring] at this
  exact this

/-- The spins that pass both tests. -/
def spins (a b t s : ℝ) : Set ℝ := {ψ | ψ ∈ Ioo 0 (2 * Real.pi) ∧ Tests a b t s ψ}

/-- **At one pole**: the share of the second vectors is the share of the spins. -/
lemma shr_eq (h : Frame x y z) {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) (Real.pi / 2)) (a b : ℝ) :
    shr (bw x y z a b) (pnt x y z t s) = ENNReal.ofReal (1 / (2 * Real.pi)) * volume (spins a b t s) := by
  have mS : MeasurableSet {q | (pnt x y z t s, q) ∈ bw x y z a b} := measurable_prodMk_left (measurable_BothWin _ _ _ _ _ _)
  have mK : MeasurableSet {ψ | Tests a b t s ψ} := by
    have : {ψ | Tests a b t s ψ} = (fun ψ : ℝ => fr3 x y z (t, s, ψ)) ⁻¹' bw x y z a b := by
      ext ψ; exact (tests_fr3 h ht hs a b ψ).symm
    rw [this]
    exact ((measurable_fr3 x y z).comp (by fun_prop)) (measurable_BothWin _ _ _ _ _ _)
  unfold shr spins
  rw [← six_turns mK (tests_per a b t s)]
  refine spin_dir (frame_at h ht s) mS (fun r q hr => ?_) fun k hk θ => ?_
  · show _ ∈ BothWin _ _ _ _ _ _ ↔ _ ∈ BothWin _ _ _ _ _ _
    unfold BothWin; simp only [mem_setOf_eq, score_smul_ref hr]
  · obtain ⟨-, e2, e3⟩ := pnt_inner (frame_at h ht s) k θ
    exact tests_iff h ht hs (root hk).1 e2 e3 a b

/-- The solid set whose volume is `vol3`. -/
def solid (a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {w | w.1 ∈ Ioo (0:ℝ) 1 ∧ w.2.1 ∈ Ioo (0:ℝ) (Real.pi / 2) ∧ w.2.2 ∈ Ioo 0 (2 * Real.pi) ∧ Tests a b w.1 w.2.1 w.2.2}

lemma measurable_solid (h : Frame x y z) (a b : ℝ) : MeasurableSet (solid a b) := by
  have : solid a b = (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) (Real.pi / 2) ×ˢ Ioo 0 (2 * Real.pi)) ∩ fr3 x y z ⁻¹' bw x y z a b := by
    ext ⟨t, s, ψ⟩
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, (tests_fr3 h h1 h2 a b ψ).2 h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, (tests_fr3 h h1 h2 a b ψ).1 h4⟩
  rw [this]
  exact (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)).inter
    ((measurable_fr3 x y z) (measurable_BothWin _ _ _ _ _ _))

lemma solid_eq (h : Frame x y z) (a b : ℝ) :
    volume (solid a b) = ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), volume (spins a b t s) := by
  have m := measurable_solid h a b
  rw [Measure.volume_eq_prod, Measure.prod_apply m, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem ht, Measure.volume_eq_prod, Measure.prod_apply (measurable_prodMk_left m), ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioo (0:ℝ) (Real.pi / 2)
    · rw [indicator_of_mem hs]; congr 1; ext ψ
      exact ⟨fun q => q.2.2, fun q => ⟨ht, hs, q⟩⟩
    · rw [indicator_of_notMem hs]
      refine measure_mono_null (fun ψ q => hs q.2.1) (measure_empty (μ := volume))
  · rw [indicator_of_notMem ht]
    refine measure_mono_null (fun ψ q => ht q.1) (measure_empty (μ := volume))

lemma measurable_shr_pnt (a b t : ℝ) : Measurable fun s => shr (bw x y z a b) (pnt x y z t s) :=
  (measurable_shr _ _ _ _ _ _).comp ((measurable_pnt x y z).comp (measurable_const.prodMk measurable_id))

lemma add_four (μ : Measure ℝ) {f g h k : ℝ → ℝ≥0∞} (mf : Measurable f) (mg : Measurable g) (mh : Measurable h) :
    ∫⁻ s, ((f s + g s) + (h s + k s)) ∂μ = ((∫⁻ s, f s ∂μ) + ∫⁻ s, g s ∂μ) + ((∫⁻ s, h s ∂μ) + ∫⁻ s, k s ∂μ) := by
  have m : Measurable fun s => f s + g s := mf.add mg
  rw [lintegral_add_left m, lintegral_add_left mf, lintegral_add_left mh]

/-- **Section 1 of the text**, in coordinates. -/
theorem frames_bw (h : Frame x y z) (a b : ℝ) : frames.real (bw x y z a b) = prob a b := by
  have hπ := Real.pi_pos
  set k := ENNReal.ofReal (1 / (2 * Real.pi)) with hk
  have kt : k ≠ ∞ := ENNReal.ofReal_ne_top
  have one : ∀ {a b : ℝ}, ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), shr (bw x y z a b) (pnt x y z t s) = k * volume (solid a b) := by
    intro a b
    rw [solid_eq h, ← lintegral_const_mul' _ _ kt]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    show _ = k * _
    rw [← lintegral_const_mul' _ _ kt]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s hs => shr_eq h ht hs a b
  have mI : ∀ a b : ℝ, Measurable fun t => ∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), shr (bw x y z a b) (pnt x y z t s) := fun a b =>
    ((measurable_shr _ _ _ _ _ _).comp (measurable_pnt x y z)).lintegral_prod_right'
  have e : frames (bw x y z a b) = k * (k * (volume (solid a b) + volume (solid (-a) (-b)) + (volume (solid (-a) b) + volume (solid a (-b))))) := by
    unfold frames
    rw [Measure.prod_apply (show MeasurableSet (bw x y z a b) from measurable_BothWin _ _ _ _ _ _)]
    change ∫⁻ p, shr (bw x y z a b) p ∂dir = _
    rw [mean_dir h (g := shr (bw x y z a b)) (measurable_shr _ _ _ _ _ _) (fun r p hr => shr_smul _ _ _ _ _ _ r p hr), ← hk]
    congr 1
    have : ∀ t, ∫⁻ s in Ioo (-Real.pi) Real.pi, shr (bw x y z a b) (pnt x y z t s) =
        ((∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), shr (bw x y z a b) (pnt x y z t s)) +
          ∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), shr (bw x y z (-a) (-b)) (pnt x y z t s)) +
        ((∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), shr (bw x y z (-a) b) (pnt x y z t s)) +
          ∫⁻ s in Ioo (0:ℝ) (Real.pi / 2), shr (bw x y z a (-b)) (pnt x y z t s)) := by
      intro t
      rw [fold_int (measurable_shr_pnt a b t)]
      simp only [shr_z h, shr_y h, shr_yz h]
      exact add_four _ (measurable_shr_pnt _ _ t) (measurable_shr_pnt _ _ t) (measurable_shr_pnt _ _ t)
    simp only [this]
    rw [add_four _ (mI _ _) (mI _ _) (mI _ _), one, one, one, one]
    ring
  have fin : ∀ a b : ℝ, volume (solid a b) ≠ ∞ := fun a b => by
    have sub : solid a b ⊆ Icc 0 1 ×ˢ Icc 0 (Real.pi / 2) ×ˢ Icc 0 (2 * Real.pi) := fun w q =>
      ⟨Ioo_subset_Icc_self q.1, Ioo_subset_Icc_self q.2.1, Ioo_subset_Icc_self q.2.2.1⟩
    exact measure_ne_top_of_subset sub (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top.ne
  unfold Measure.real
  rw [e, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fin _ _, fin _ _⟩) (ENNReal.add_ne_top.2 ⟨fin _ _, fin _ _⟩),
    ENNReal.toReal_add (fin _ _) (fin _ _), ENNReal.toReal_add (fin _ _) (fin _ _), hk, ENNReal.toReal_ofReal (by positivity)]
  unfold prob vol3 Measure.real solid
  field_simp; ring

/-- The third axis of a contact. -/
lemma exists_axis {x y : E} (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (xy : ⟪x, y⟫_ℝ = 0) : ∃ z, Frame x y z := by
  obtain ⟨z, hz⟩ := Polygon.exists_third nx ny xy
  exact ⟨z, by first | exact hz | exact ⟨nx, ny, hz.1, xy, hz.2.1, hz.2.2⟩ | exact ⟨hz.nb, hz.nc, hz.na, hz.bc, (real_inner_comm _ _).trans hz.ab, (real_inner_comm _ _).trans hz.ac⟩⟩

/-- A mate of `x`, in the plane of `y` and `z`; the other mate is orthogonal to it. -/
lemma mates_at (h : Frame x y z) {m n : E} (hm : Frame x m n) {α : ℝ} (hα : Real.cos α ^ 2 = ⟪y, m⟫_ℝ ^ 2) :
    ∃ a, (a = α ∨ a = -α) ∧ (m = mx y z a ∨ m = -mx y z a) ∧ (n = mx y z (a - Real.pi / 2) ∨ n = -mx y z (a - Real.pi / 2)) := by
  have em := frame_expand h m
  have en := frame_expand h n
  have nm := h.norm_sq m
  have nn := h.norm_sq n
  have mn : ⟪m, n⟫_ℝ = ⟪m, y⟫_ℝ * ⟪n, y⟫_ℝ + ⟪m, z⟫_ℝ * ⟪n, z⟫_ℝ := by
    nth_rw 1 [em, en]
    rw [inner_three h, real_inner_comm, hm.ab]; ring
  rw [hm.nb, real_inner_comm, hm.ab] at nm
  rw [hm.nc, real_inner_comm, hm.ac] at nn
  rw [real_inner_comm, hm.ab, zero_smul, zero_add] at em
  rw [real_inner_comm, hm.ac, zero_smul, zero_add] at en
  rw [hm.bc] at mn
  rw [real_inner_comm] at hα
  set c := ⟪m, y⟫_ℝ
  set s := ⟪m, z⟫_ℝ
  set c' := ⟪n, y⟫_ℝ
  set s' := ⟪n, z⟫_ℝ
  have cs := Real.sin_sq_add_cos_sq α
  have hs : Real.sin α ^ 2 = s ^ 2 := by linarith
  have key : ∃ a, (a = α ∨ a = -α) ∧ ((c = Real.cos a ∧ s = Real.sin a) ∨ (c = -Real.cos a ∧ s = -Real.sin a)) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hα with q | q <;> rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with r | r
    · exact ⟨α, .inl rfl, .inl ⟨q.symm, r.symm⟩⟩
    · exact ⟨-α, .inr rfl, .inl ⟨by rw [Real.cos_neg]; exact q.symm, by rw [Real.sin_neg]; linarith⟩⟩
    · exact ⟨-α, .inr rfl, .inr ⟨by rw [Real.cos_neg]; linarith, by rw [Real.sin_neg]; linarith⟩⟩
    · exact ⟨α, .inl rfl, .inr ⟨by linarith, by linarith⟩⟩
  obtain ⟨a, ha, k⟩ := key
  have k2 : c ^ 2 + s ^ 2 = 1 := by linarith
  have k3 : (c' = s ∧ s' = -c) ∨ (c' = -s ∧ s' = c) := by
    have d : (c * s' - s * c') ^ 2 = 1 := by linear_combination (c' ^ 2 + s' ^ 2) * k2 - nn - (c * c' + s * s') * (-mn)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (d.trans (one_pow 2).symm) with q | q
    · right; constructor
      · linear_combination -c' * k2 + -c * mn - s * q
      · linear_combination -s' * k2 + -s * mn + c * q
    · left; constructor
      · linear_combination -c' * k2 + -c * mn - s * q
      · linear_combination -s' * k2 + -s * mn + c * q
  refine ⟨a, ha, ?_, ?_⟩
  · rcases k with ⟨q, r⟩ | ⟨q, r⟩
    · left; rw [em, q, r]; rfl
    · right; rw [em, q, r]; unfold mx; module
  · unfold mx; rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    rcases k with ⟨q, r⟩ | ⟨q, r⟩ <;> rcases k3 with ⟨q', r'⟩ | ⟨q', r'⟩
    · left; rw [en, q', r', q, r]
    · right; rw [en, q', r', q, r]; module
    · right; rw [en, q', r', q, r]; module
    · left; rw [en, q', r', q, r]; module

lemma prob_neg_left (a b : ℝ) : prob (-a) b = prob a b := by unfold prob; rw [neg_neg]; ring
lemma prob_neg_right (a b : ℝ) : prob a (-b) = prob a b := by unfold prob; rw [neg_neg]; ring

/-- **Section 1 of the text**: any two bases with `x ⟂ y`. -/
theorem reduction : ReductionTheorem := by
  intro x m n y m' n' h1 h2 xy α β hα hβ
  obtain ⟨z, h⟩ := exists_axis h1.na h2.na xy
  have h' : Frame y x z := ⟨h.nb, h.na, h.nc, (real_inner_comm x y).trans h.ab, h.bc, h.ac⟩
  obtain ⟨a, ha, a1, a2⟩ := mates_at h h1 hα
  obtain ⟨b, hb, b1, b2⟩ := mates_at h' h2 hβ
  rw [both_congr (.inl rfl) a1 a2 (.inl rfl) b1 b2]
  refine (frames_bw h a b).trans ?_
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp only [prob_neg_left, prob_neg_right]

end ThirtyFiveContacts
