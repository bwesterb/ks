import TenBases.Main

/-!
# Caps, gaps and their shares of the sphere

`sh A` is the share of the unit ball taken by the set `A` (all sets here are cones, so this is
the share of the sphere).  `cap v`: the directions less than 45 degrees from the line of `v`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace StarBases

open TenBases

/-- `p` is less than 45 degrees from the line of `v`. -/
def Near (p v : E) : Prop := ‖p‖ ^ 2 * ‖v‖ ^ 2 < 2 * ⟪p, v⟫_ℝ ^ 2

/-- The directions less than 45 degrees from the line of `v`. -/
def cap (v : E) : Set E := {p | Near p v}

/-- The directions in no cap of `a`, `b`, `c`. -/
def gap (a b c : E) : Set E := {p | ¬Near p a ∧ ¬Near p b ∧ ¬Near p c}

/-- The share of the unit ball taken by `A`. -/
noncomputable def sh (A : Set E) : ℝ := ballMeasure.real A / (4 / 3 * Real.pi)

/-- `cos 45°`. -/
noncomputable def c45 : ℝ := Real.sqrt (1 / 2)

/-- The share of a gap, `3/√2 - 2 = 0.1213…`. -/
noncomputable def g : ℝ := 3 * c45 - 2

lemma c45_sq : c45 ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
lemma c45_gt : 0.7071 < c45 := by unfold c45; rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma c45_lt : c45 < 0.70711 := by unfold c45; rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma ball_pos : (0 : ℝ) < 4 / 3 * Real.pi := by positivity

lemma measurableSet_cap (v : E) : MeasurableSet (cap v) :=
  (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

lemma gap_eq (a b c : E) : gap a b c = (cap a ∪ cap b ∪ cap c)ᶜ := by
  ext p; simp only [gap, cap, mem_ofPred_eq, mem_compl_iff, mem_union, not_or, and_assoc]

lemma measurableSet_gap (a b c : E) : MeasurableSet (gap a b c) := by
  rw [gap_eq]
  exact (((measurableSet_cap a).union (measurableSet_cap b)).union (measurableSet_cap c)).compl

/-! ### `sh` is a finite measure -/

lemma sh_nonneg (A : Set E) : 0 ≤ sh A := div_nonneg measureReal_nonneg ball_pos.le

lemma sh_mono {A B : Set E} (h : A ⊆ B) : sh A ≤ sh B :=
  div_le_div_of_nonneg_right (measureReal_mono h) ball_pos.le

lemma sh_union_le (A B : Set E) : sh (A ∪ B) ≤ sh A + sh B := by
  unfold sh; rw [← add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le A B) ball_pos.le

lemma sh_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set E) :
    sh (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, sh (f i) := by
  unfold sh; rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (measureReal_biUnion_finset_le s f) ball_pos.le

lemma sh_union {A B : Set E} (h : Disjoint A B) (hB : MeasurableSet B) :
    sh (A ∪ B) = sh A + sh B := by
  unfold sh; rw [← add_div, measureReal_union h hB]

lemma sh_univ : sh univ = 1 := by
  unfold sh
  rw [Measure.real, ballMeasure_univ, ENNReal.toReal_ofReal ball_pos.le, div_self ball_pos.ne']

lemma sh_compl {A : Set E} (h : MeasurableSet A) : sh Aᶜ = 1 - sh A := by
  have := sh_union (disjoint_compl_right (a := A)) h.compl
  rw [union_compl_self, sh_univ] at this
  linarith

/-! ### Scaling -/

lemma near_smul (p v : E) {r : ℝ} (hr : r ≠ 0) : Near p (r • v) ↔ Near p v := by
  have h : 0 < r ^ 2 := by positivity
  unfold Near
  rw [norm_smul, inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [show ‖p‖ ^ 2 * (r ^ 2 * ‖v‖ ^ 2) = r ^ 2 * (‖p‖ ^ 2 * ‖v‖ ^ 2) by ring,
    show 2 * (r ^ 2 * ⟪p, v⟫_ℝ ^ 2) = r ^ 2 * (2 * ⟪p, v⟫_ℝ ^ 2) by ring]
  exact mul_lt_mul_iff_right₀ h

/-- The unit vector on the line of `v`. -/
noncomputable def un (v : E) : E := ‖v‖⁻¹ • v

lemma norm_un {v : E} (h : v ≠ 0) : ‖un v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h

lemma cap_un {v : E} (h : v ≠ 0) : cap (un v) = cap v := by
  ext p; exact near_smul p v (inv_ne_zero (norm_ne_zero_iff.mpr h))

lemma inner_un {v w : E} (h : ⟪v, w⟫_ℝ = 0) : ⟪un v, un w⟫_ℝ = 0 := by
  simp [un, inner_smul_left, inner_smul_right, h]

lemma gap_un {a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    gap (un a) (un b) (un c) = gap a b c := by
  rw [gap_eq, gap_eq, cap_un ha, cap_un hb, cap_un hc]

lemma near_unit {p v : E} (h : ‖v‖ = 1) : Near p v ↔ 1 / 2 * ‖p‖ ^ 2 < ⟪p, v⟫_ℝ ^ 2 := by
  unfold Near; rw [h]; constructor <;> intro h <;> linarith

/-! ### Two near rays are not orthogonal -/

/-- Parseval in coordinates of an orthonormal frame. -/
lemma norm_sq_frame {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) (u w : E) :
    ⟪u, w⟫_ℝ = ⟪u, a⟫_ℝ * ⟪w, a⟫_ℝ + ⟪u, b⟫_ℝ * ⟪w, b⟫_ℝ + ⟪u, c⟫_ℝ * ⟪w, c⟫_ℝ := by
  have h0 : ∀ v : E, ‖v‖ = 1 → v ≠ 0 := fun v h => by rintro rfl; simp at h
  have := frame_inner a b c (h0 a ha) (h0 b hb) (h0 c hc) hab hac hbc u w
  simpa [ha, hb, hc] using this

lemma bessel_two (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (p : E) :
    ⟪p, a⟫_ℝ ^ 2 + ⟪p, b⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 := by
  have h := real_inner_self_nonneg (x := p - ⟪p, a⟫_ℝ • a - ⟪p, b⟫_ℝ • b)
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
    hab, hba, haa, hbb, real_inner_comm p a, real_inner_comm p b] at h
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith

/-- Two rays less than 45 degrees from the same direction are not orthogonal. -/
lemma near_not_orth {p v w : E} (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hv : Near p v) (hw : Near p w) :
    ⟪v, w⟫_ℝ ≠ 0 := by
  intro h
  have h1 := bessel_two (un v) (un w) (norm_un hv0) (norm_un hw0) (inner_un h) p
  have h2 : p ∈ cap (un v) := by rw [cap_un hv0]; exact hv
  have h3 : p ∈ cap (un w) := by rw [cap_un hw0]; exact hw
  have h2 := (near_unit (norm_un hv0)).mp h2
  have h3 := (near_unit (norm_un hw0)).mp h3
  linarith

/-! ### The share of a cap and of a gap -/

lemma sh_cone (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a : E) (ha : ‖a‖ = 1) :
    sh {u : E | t * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2} = 1 - Real.sqrt t := by
  have hs : Real.sqrt t < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using ht1
  unfold sh
  rw [Measure.real, measure_cone_gen t ht0 ht1 a ha, ENNReal.toReal_ofReal
    (mul_nonneg ball_pos.le (by linarith)), mul_div_cancel_left₀ _ ball_pos.ne']

lemma cap_unit {a : E} (ha : ‖a‖ = 1) : cap a = {u : E | 1 / 2 * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2} := by
  ext p; exact near_unit ha

lemma sh_cap {a : E} (ha : a ≠ 0) : sh (cap a) = 1 - c45 := by
  rw [← cap_un ha, cap_unit (norm_un ha), sh_cone _ (by norm_num) (by norm_num) _ (norm_un ha)]
  rfl

lemma disjoint_cap {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) :
    Disjoint (cap a) (cap b) :=
  Set.disjoint_left.mpr fun _ h1 h2 => near_not_orth ha hb h1 h2 hab

/-- The share of the gap of a base is `3/√2 - 2`. -/
lemma sh_gap {a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫_ℝ = 0)
    (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) : sh (gap a b c) = g := by
  rw [gap_eq, sh_compl (((measurableSet_cap a).union (measurableSet_cap b)).union
    (measurableSet_cap c)), sh_union (Set.disjoint_union_left.mpr
    ⟨disjoint_cap ha hc hac, disjoint_cap hb hc hbc⟩) (measurableSet_cap c),
    sh_union (disjoint_cap ha hb hab) (measurableSet_cap b), sh_cap ha, sh_cap hb, sh_cap hc]
  unfold g; ring

/-! ### Reflections -/

/-- The reflection that turns `e` around and fixes everything orthogonal to `e`. -/
noncomputable def refl (e : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e)ᗮ.reflection

lemma refl_self (e : E) : refl e e = -e :=
  Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg
    (Submodule.mem_span_singleton_self e)

lemma refl_orth {e v : E} (h : ⟪e, v⟫_ℝ = 0) : refl e v = v :=
  Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h)

lemma refl_refl (e v : E) : refl e (refl e v) = v := Submodule.reflection_reflection _ v

lemma inner_refl (e p v : E) : ⟪refl e p, v⟫_ℝ = ⟪p, refl e v⟫_ℝ := by
  rw [← (refl e).inner_map_map p (refl e v), refl_refl]

lemma sh_refl (e : E) (A : Set E) : sh (refl e ⁻¹' A) = sh A := by
  have h : ballMeasure (refl e ⁻¹' A) = ballMeasure A := by
    unfold ballMeasure
    rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet,
      Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
    have : refl e ⁻¹' A ∩ Metric.ball 0 1 = refl e ⁻¹' (A ∩ Metric.ball 0 1) := by
      ext p; simp
    rw [this]
    exact (refl e).measurePreserving.measure_preimage_equiv
      (f := (refl e).toHomeomorph.toMeasurableEquiv) _
  unfold sh Measure.real; rw [h]

lemma near_refl (e p v : E) : Near (refl e p) v ↔ Near p (refl e v) := by
  unfold Near; rw [inner_refl, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

lemma near_neg (p v : E) : Near p (-v) ↔ Near p v := by unfold Near; simp

end StarBases
