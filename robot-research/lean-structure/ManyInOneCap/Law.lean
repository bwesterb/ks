import ManyInOneCap.Azimuth

/-!
# Averages over the sphere: the height is uniform, and a Legendre polynomial over a cap

`law`: for a uniform direction `q` the number `|q · x|` is uniform on `[0, 1]`.  `cap_mean`: the integral of
`P_{2m}(p · q)` over the cap of `x` is `P_{2m}(p · x)` times the integral of `P_{2m}(q · x)`, which is `c J_{2m}`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open TriangleRules OverlapIslands
open StarBases (sh c45)
open TenBases (ballMeasure)

namespace ManyInOneCap

instance : IsFiniteMeasure ballMeasure := ⟨by rw [TenBases.ballMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- `|q · x|` for the direction `q`. -/
noncomputable def ht (x q : E) : ℝ := |⟪q, x⟫_ℝ| / ‖q‖

lemma ht_meas (x : E) : Measurable (ht x) := by unfold ht; fun_prop

lemma ht_nonneg (x q : E) : 0 ≤ ht x q := by unfold ht; positivity

lemma ht_le {x : E} (hx : ‖x‖ = 1) (q : E) : ht x q ≤ 1 := by
  unfold ht
  have := abs_real_inner_le_norm q x
  rw [hx, mul_one] at this
  exact div_le_one_of_le₀ this (norm_nonneg _)

lemma ht_sq (x q : E) : ht x q ^ 2 = ⟪q, x⟫_ℝ ^ 2 / ‖q‖ ^ 2 := by unfold ht; rw [div_pow, sq_abs]

lemma lt_ht {a : ℝ} (ha : 0 < a) (x q : E) : a < ht x q ↔ a ^ 2 * ‖q‖ ^ 2 < ⟪q, x⟫_ℝ ^ 2 := by
  by_cases hq : q = 0
  · subst hq; simp [ht, ha.le]
  · have := norm_pos_iff.2 hq
    rw [ht, lt_div_iff₀ this, ← sq_abs ⟪q, x⟫_ℝ, ← mul_pow, sq_lt_sq₀ (by positivity) (abs_nonneg _)]

/-- **The height of a uniform direction is uniform.** -/
theorem law {x : E} (hx : ‖x‖ = 1) :
    Measure.map (ht x) ballMeasure = ENNReal.ofReal (4 / 3 * Real.pi) • volume.restrict (Ioc (0:ℝ) 1) := by
  have hπ := StarBases.ball_pos
  have : IsFiniteMeasure (Measure.map (ht x) ballMeasure) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply (ht_meas x) measurableSet_Iic, Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  rcases lt_trichotomy a 0 with h | rfl | h
  · have e1 : ht x ⁻¹' Iic a = ∅ := eq_empty_of_forall_notMem fun q hq => by
      have : ht x q ≤ a := hq
      linarith [ht_nonneg x q]
    have e2 : Iic a ∩ Ioc 0 1 = ∅ := eq_empty_of_forall_notMem fun t ht => by linarith [ht.1.out, ht.2.1]
    rw [e1, e2]; simp
  · have e2 : Iic (0:ℝ) ∩ Ioc 0 1 = ∅ := eq_empty_of_forall_notMem fun t ht => by linarith [ht.1.out, ht.2.1]
    rw [e2, measure_empty, mul_zero]
    have sub : ht x ⁻¹' Iic 0 ⊆ ((ℝ ∙ x)ᗮ : Submodule ℝ E) := fun q hq => by
      have h0 : ht x q = 0 := le_antisymm hq (ht_nonneg _ _)
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      by_cases q0 : q = 0
      · rw [q0, inner_zero_left]
      · unfold ht at h0
        rcases div_eq_zero_iff.1 h0 with h | h
        · exact abs_eq_zero.1 h
        · exact absurd (norm_eq_zero.1 h) q0
    refine measure_mono_null sub (le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) bot_le)
    refine (Measure.addHaar_submodule _ _ fun h => ?_).le
    have : x ∈ (ℝ ∙ x)ᗮ := by rw [h]; trivial
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq, hx] at this
    norm_num at this
  · rcases lt_or_ge a 1 with h1 | h1
    · have e1 : ht x ⁻¹' Iic a = {u : E | a ^ 2 * ‖u‖ ^ 2 < ⟪u, x⟫_ℝ ^ 2}ᶜ := by
        ext q; simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_ofPred_eq, ← lt_ht h, not_lt]
      have e2 : Iic a ∩ Ioc 0 1 = Ioc 0 a := by ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]; constructor
                                                · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
                                                · rintro ⟨h2, h3⟩; exact ⟨h3, h2, by linarith⟩
      rw [e1, e2, measure_compl (TenBases.ConeGen.measurableSet_coneT _ _) (measure_ne_top _ _), TenBases.ballMeasure_univ,
        TenBases.measure_cone_gen _ (by positivity) (by nlinarith) x hx, Real.sqrt_sq h.le, Real.volume_Ioc,
        ← ENNReal.ofReal_sub _ (mul_nonneg hπ.le (by linarith)), ← ENNReal.ofReal_mul hπ.le]
      congr 1; ring
    · have e1 : ht x ⁻¹' Iic a = univ := eq_univ_of_forall fun q => (ht_le hx q).trans h1
      have e2 : Iic a ∩ Ioc 0 1 = Ioc 0 1 := inter_eq_right.2 fun t ht => ht.2.trans h1
      rw [e1, e2, TenBases.ballMeasure_univ, Real.volume_Ioc]; simp

lemma pe_cont (c : List ℤ) : Continuous (pe c) := by
  induction c with
  | nil => exact continuous_const
  | cons a l ih => 
    have : pe (a :: l) = fun x => a + x * pe l x := by funext x; simp
    rw [this]; fun_prop

lemma sq_div_mem {p : E} (hp : ‖p‖ = 1) (q : E) : ⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2 ∈ Icc (0:ℝ) 1 := by
  rw [real_inner_comm, ← ht_sq]
  exact ⟨sq_nonneg _, pow_le_one₀ (ht_nonneg _ _) (ht_le hp q)⟩

lemma pe_integrable (c : List ℤ) {p : E} (hp : ‖p‖ = 1) :
    Integrable (fun q : E => pe c (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2)) ballMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pe_cont c).continuousOn
  refine Integrable.of_bound (((pe_cont c).measurable.comp (by fun_prop)).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun q => hC _ (sq_div_mem hp q))

lemma iso_preserving (R : E ≃ₗᵢ[ℝ] E) : MeasurePreserving R ballMeasure ballMeasure := by
  have h := R.measurePreserving.restrict_preimage (s := Metric.ball (0:E) 1) Metric.isOpen_ball.measurableSet
  have e : R ⁻¹' Metric.ball (0:E) 1 = Metric.ball 0 1 := by ext q; simp
  rwa [e] at h

/-- The directions at a height more than `c` above the plane orthogonal to `x`. -/
def above (x : E) (c : ℝ) : Set E := ht x ⁻¹' Ioi c

lemma above_meas (x : E) (c : ℝ) : MeasurableSet (above x c) := ht_meas x measurableSet_Ioi

lemma above_ne {x q : E} {c : ℝ} (hc : 0 ≤ c) (h : q ∈ above x c) : q ≠ 0 := by
  rintro rfl
  have : c < ht x 0 := h
  simp [ht] at this; linarith

/-- An integral over a cap of a function of the height. -/
lemma int_height {x : E} (hx : ‖x‖ = 1) {c : ℝ} (hc : 0 ≤ c) (l : List ℤ) :
    ∫ q in above x c, pe l (⟪q, x⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure = 4 / 3 * Real.pi * ∫ t in Ioc c 1, pe l (t ^ 2) := by
  have hπ := StarBases.ball_pos
  have h := setIntegral_map (μ := ballMeasure) (g := ht x) (f := fun t => pe l (t ^ 2)) (s := Ioi c) measurableSet_Ioi
    (((pe_cont l).comp (continuous_pow 2)).aestronglyMeasurable) (ht_meas x).aemeasurable
  simp only [ht_sq] at h
  unfold above
  rw [← h, law hx, Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict measurableSet_Ioi,
    ENNReal.toReal_ofReal hπ.le, smul_eq_mul]
  congr 3
  ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, hc.trans_lt h1, h2⟩

/-- **A Legendre polynomial over a cap** (any size). -/
theorem cap_mean {m : ℕ} (hm : m ≤ 7) {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1) {c : ℝ} (hc : 0 ≤ c) :
    ∫ q in above x c, pe (leg m) (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure =
      pe (leg m) (⟪p, x⟫_ℝ ^ 2) / 4 ^ m * (4 / 3 * Real.pi * ∫ t in Ioc c 1, pe (leg m) (t ^ 2)) := by
  obtain ⟨b, rfl⟩ := TenBases.exists_basis x hx
  have hω := Complex.isPrimitiveRoot_exp 15 (by norm_num)
  set ω := Complex.exp (2 * Real.pi * Complex.I / (15 : ℕ))
  have n1 : ∀ k : ℕ, ‖ω ^ k‖ = 1 := fun k => by rw [norm_pow, hω.norm'_eq_one (by norm_num), one_pow]
  have key : ∀ k : ℕ, ∫ q in above (b 0) c, pe (leg m) (⟪p, turn b (n1 k) q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure =
      ∫ q in above (b 0) c, pe (leg m) (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure := by
    intro k
    have h := (iso_preserving (turn b (n1 k))).setIntegral_preimage_emb
      (turn b (n1 k)).toHomeomorph.measurableEmbedding (fun q => pe (leg m) (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2)) (above (b 0) c)
    rw [← h]
    have e : turn b (n1 k) ⁻¹' above (b 0) c = above (b 0) c := by
      ext q; simp only [above, mem_preimage, ht, turn_axis, LinearIsometryEquiv.norm_map]
    rw [e]; simp only [LinearIsometryEquiv.norm_map]
  have int : ∀ k ∈ Finset.range 15, Integrable (fun q => pe (leg m) (⟪p, turn b (n1 k) q⟫_ℝ ^ 2 / ‖q‖ ^ 2))
      (ballMeasure.restrict (above (b 0) c)) := fun k _ => by
    have := (iso_preserving (turn b (n1 k))).integrable_comp_of_integrable (pe_integrable (leg m) hp)
    simp only [Function.comp_def, LinearIsometryEquiv.norm_map] at this
    exact this.restrict
  have s1 := integral_finsetSum (Finset.range 15) int
  rw [Finset.sum_congr rfl fun k _ => key k, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1
  have s2 : ∫ q in above (b 0) c, ∑ k ∈ Finset.range 15, pe (leg m) (⟪p, turn b (n1 k) q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure =
      ∫ q in above (b 0) c, (15:ℕ) * (pe (leg m) (⟪p, b 0⟫_ℝ ^ 2) / 4 ^ m) * pe (leg m) (⟪q, b 0⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure := by
    refine setIntegral_congr_fun (above_meas _ _) fun q hq => ?_
    rw [mean_turn b hm (by omega) hω n1 hp (above_ne hc hq)]; ring
  rw [s2, integral_const_mul, int_height hx hc] at s1
  have : ((15:ℕ):ℝ) ≠ 0 := by norm_num
  rw [mul_assoc] at s1
  exact (mul_left_cancel₀ this s1).symm

/-! ### The numbers `J` -/

/-- Divide the coefficient of `tⁱ` (of `x²ⁱ`) by `2i + 1`: a primitive is `x prim(x²)`. -/
def prim (l : List ℤ) : List ℤ := l.zipIdx.map fun a => a.1 / (2 * a.2 + 1 : ℤ)

lemma prim_ok : ∀ m ≤ 7, dd 0 (prim (leg m)) = leg m ∧ (1 ≤ m → (prim (leg m)).sum = 0) := by decide +kernel

/-- `J_{2m} = (1/c) ∫_c^1 P_{2m}`, `c = 1/√2`: a rational number (`int_leg`). -/
noncomputable def J (m : ℕ) : ℝ := -pe (prim (leg m)) (1 / 2) / 4 ^ m

lemma int_leg_gen {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ 7) {c : ℝ} (hc : c ≤ 1) :
    ∫ t in Ioc c 1, pe (leg m) (t ^ 2) = -(c * pe (prim (leg m)) (c ^ 2)) := by
  obtain ⟨e1, e2⟩ := prim_ok m hm
  have d : ∀ t ∈ uIcc c 1, HasDerivAt (fun t : ℝ => t ^ (0 + 1) * pe (prim (leg m)) (t ^ 2)) (pe (leg m) (t ^ 2)) t := fun t _ => by
    have := der_pe (prim (leg m)) 0 t
    rwa [e1, pow_zero, one_mul] at this
  rw [← intervalIntegral.integral_of_le hc, intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (((pe_cont _).comp (continuous_pow 2)).intervalIntegrable _ _)]
  simp [pe_one, e2 h1]

lemma int_leg {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ 7) : ∫ t in Ioc c45 1, pe (leg m) (t ^ 2) = 4 ^ m * (c45 * J m) := by
  rw [int_leg_gen h1 hm (by linarith [StarBases.c45_lt]), StarBases.c45_sq]; unfold J; field_simp

lemma cap_above {x : E} (hx : ‖x‖ = 1) : StarBases.cap x = above x c45 := by
  ext q
  rw [StarBases.cap_unit hx]
  show _ ↔ c45 < ht x q
  rw [lt_ht (by linarith [StarBases.c45_gt]), StarBases.c45_sq]; rfl

/-- The Legendre polynomial `P_{2m}` as a function of the square. -/
noncomputable def P (m : ℕ) (w : ℝ) : ℝ := pe (leg m) w / 4 ^ m

/-- **The integral over the cap**: `∫_{cap x} P_{2m}(p · q) dq = (4π/3) c J_{2m} P_{2m}(p · x)`. -/
theorem cap_leg {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ 7) {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1) :
    ∫ q in StarBases.cap x, P m (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure = 4 / 3 * Real.pi * (c45 * J m * P m (⟪p, x⟫_ℝ ^ 2)) := by
  unfold P
  rw [integral_div, cap_above hx, cap_mean hm hx hp (by linarith [StarBases.c45_gt]), int_leg h1 hm]; field_simp

/-- The integral over the whole sphere is 0. -/
theorem all_leg {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ 7) {p : E} (hp : ‖p‖ = 1) :
    ∫ q, P m (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure = 0 := by
  have h := int_height hp le_rfl (leg m)
  rw [int_leg_gen h1 hm zero_le_one, zero_mul, neg_zero, mul_zero] at h
  have e : above p 0 =ᵐ[ballMeasure] univ := by
    rw [ae_eq_univ]
    have : (above p 0)ᶜ = ht p ⁻¹' Iic 0 := by ext q; simp [above]
    rw [this, ← Measure.map_apply (ht_meas p) measurableSet_Iic, law hp, Measure.smul_apply, Measure.restrict_apply measurableSet_Iic]
    have e2 : Iic (0:ℝ) ∩ Ioc 0 1 = ∅ := eq_empty_of_forall_notMem fun t ht => by linarith [ht.1.out, ht.2.1]
    rw [e2]; simp
  rw [setIntegral_congr_set e, setIntegral_univ] at h
  unfold P
  rw [integral_div]
  simp only [real_inner_comm _ p] at h ⊢
  rw [h, zero_div]

end ManyInOneCap
