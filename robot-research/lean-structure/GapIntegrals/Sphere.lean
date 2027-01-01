import GapIntegrals.Event
import FrameCover.Volume

/-!
# Means over the sphere: height uniform, azimuth uniform
-/

open MeasureTheory Set TriangleRules FrameCover
open scoped InnerProductSpace ENNReal
namespace GapIntegrals

/-- The uniform mean over the ball. -/
noncomputable def bm : Measure E := (TenBases.ballMeasure univ)⁻¹ • TenBases.ballMeasure

theorem meas_cy : Measurable fun q : ℝ × ℝ => cy q.1 q.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i
  · exact measurable_fst
  · exact ((measurable_const.sub (measurable_fst.pow_const 2)).sqrt).mul (Real.measurable_cos.comp measurable_snd).abs
  · exact ((measurable_const.sub (measurable_fst.pow_const 2)).sqrt).mul (Real.measurable_sin.comp measurable_snd).abs

theorem slice {F : (Fin 3 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (ab ax p) ∂bm = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ θ, F (cy t θ) ∂circ := by
  have fin : IsFiniteMeasure TenBases.ballMeasure := HoleLimits.ball_finite
  have b0 : TenBases.ballMeasure univ ≠ 0 := by rw [TenBases.ballMeasure_univ]; simpa using StarBases.ball_pos
  have m2 := HoleLimits.meas_ab2
  have key : bm.map (fun p => ab ax p) = ((volume.restrict (Ioo (0 : ℝ) 1)).prod circ).map fun q => cy q.1 q.2 := by
    ext C hC
    rw [Measure.map_apply m2 hC, Measure.map_apply meas_cy hC, Measure.prod_apply (meas_cy hC)]
    have s := sh_slice hC
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at s
    have mt : Measurable fun t => circ {θ | cy t θ ∈ C} := measurable_measure_prodMk_left (meas_cy hC)
    rw [show ∫ t in Ioo (0 : ℝ) 1, circ.real {θ | cy t θ ∈ C} = (∫⁻ t in Ioo (0 : ℝ) 1, circ {θ | cy t θ ∈ C}).toReal from
      integral_toReal mt.aemeasurable (Filter.Eventually.of_forall fun t => measure_lt_top _ _)] at s
    have n1 : bm ((fun p => ab ax p) ⁻¹' C) ≠ ∞ := by
      unfold bm; rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 b0) (measure_ne_top _ _)
    have n2 : ∫⁻ t in Ioo (0 : ℝ) 1, circ {θ | cy t θ ∈ C} ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioo (0 : ℝ) 1, circ univ) ?_ (lintegral_mono fun t => measure_mono (subset_univ _))
      rw [lintegral_const]; exact ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)
    refine (ENNReal.toReal_eq_toReal_iff' n1 n2).1 (Eq.trans ?_ s)
    unfold bm StarBases.sh Measure.real
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, TenBases.ballMeasure_univ, ENNReal.toReal_ofReal StarBases.ball_pos.le,
      ← div_eq_inv_mul]; rfl
  have a : ∫⁻ p, F (ab ax p) ∂bm = ∫⁻ c, F c ∂(bm.map fun p => ab ax p) := (lintegral_map hF m2).symm
  rw [a, key, lintegral_map hF meas_cy]
  exact lintegral_prod _ (hF.comp meas_cy).aemeasurable

theorem shift (f : ℝ → ℝ≥0∞) (a b c : ℝ) : ∫⁻ x in Ioo (a + c) (b + c), f x = ∫⁻ x in Ioo a b, f (x + c) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← lintegral_add_right_eq_self _ c]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ Ioo a b
  · rw [indicator_of_mem h, indicator_of_mem (show x + c ∈ Ioo (a + c) (b + c) from ⟨by linarith [h.1], by linarith [h.2]⟩)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show x + c ∉ Ioo (a + c) (b + c) from fun k => h ⟨by linarith [k.1], by linarith [k.2]⟩)]

theorem reflect (f : ℝ → ℝ≥0∞) (a b c : ℝ) : ∫⁻ x in Ioo (c - b) (c - a), f x = ∫⁻ x in Ioo a b, f (c - x) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← lintegral_sub_left_eq_self _ c]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ Ioo a b
  · rw [indicator_of_mem h, indicator_of_mem (show c - x ∈ Ioo (c - b) (c - a) from ⟨by linarith [h.2], by linarith [h.1]⟩)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show c - x ∉ Ioo (c - b) (c - a) from fun k => h ⟨by linarith [k.2], by linarith [k.1]⟩)]

theorem split (f : ℝ → ℝ≥0∞) {a b c : ℝ} (h1 : a < b) (h2 : b < c) : ∫⁻ x in Ioo a c, f x = (∫⁻ x in Ioo a b, f x) + ∫⁻ x in Ioo b c, f x := by
  have e : Ioo a c = Ioc a b ∪ Ioo b c := (Ioc_union_Ioo_eq_Ioo h1.le h2).symm
  rw [e, lintegral_union measurableSet_Ioo (disjoint_left.2 fun x h k => absurd (mem_Ioo.1 k).1 (not_lt.2 (mem_Ioc.1 h).2))]
  congr 1
  exact setLIntegral_congr Ioo_ae_eq_Ioc.symm

/-- Functions of `|cos θ|`, `|sin θ|`: a quarter of the circle is enough. -/
theorem fold (G : ℝ → ℝ → ℝ≥0∞) : ∫⁻ θ, G |Real.cos θ| |Real.sin θ| ∂circ =
    ENNReal.ofReal (2 / Real.pi) * ∫⁻ φ in Ioo 0 (Real.pi / 2), G (Real.cos φ) (Real.sin φ) := by
  have T := Real.pi_pos
  let f : ℝ → ℝ≥0∞ := fun θ => G |Real.cos θ| |Real.sin θ|
  have q : ∫⁻ x in Ioo 0 (Real.pi / 2), f x = ∫⁻ φ in Ioo 0 (Real.pi / 2), G (Real.cos φ) (Real.sin φ) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [f]
    rw [abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩), abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2]))]
  have h1 : ∫⁻ x in Ioo (Real.pi / 2) Real.pi, f x = ∫⁻ x in Ioo 0 (Real.pi / 2), f x := by
    have := reflect f 0 (Real.pi / 2) Real.pi
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_zero] at this
    rw [this]; refine lintegral_congr fun x => ?_
    simp [f, Real.cos_pi_sub, Real.sin_pi_sub]
  have h2 : ∫⁻ x in Ioo 0 Real.pi, f x = 2 * ∫⁻ x in Ioo 0 (Real.pi / 2), f x := by
    rw [split f (b := Real.pi / 2) (by linarith) (by linarith), h1, two_mul]
  have h3 : ∫⁻ x in Ioo Real.pi (2 * Real.pi), f x = ∫⁻ x in Ioo 0 Real.pi, f x := by
    have := shift f 0 Real.pi Real.pi
    rw [zero_add, ← two_mul] at this
    rw [this]; refine lintegral_congr fun x => ?_
    simp [f, Real.cos_add_pi, Real.sin_add_pi]
  have h4 : ∫⁻ x in Ioc 0 (2 * Real.pi), f x = 4 * ∫⁻ x in Ioo 0 (Real.pi / 2), f x := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, split f (b := Real.pi) T (by linarith), h3, h2]
    generalize (∫⁻ x in Ioo 0 (Real.pi / 2), f x) = z
    rw [← add_mul]; norm_num
  change ∫⁻ θ, f θ ∂circ = _
  unfold circ
  rw [lintegral_smul_measure, h4, q, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp; norm_num

/-- The two together. -/
theorem sphere {F : (Fin 3 → ℝ) → ℝ≥0∞} (hF : Measurable F) : ∫⁻ p, F (ab ax p) ∂bm =
    ENNReal.ofReal (2 / Real.pi) * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ φ in Ioo 0 (Real.pi / 2), F ![t, ha t φ, hb t φ] := by
  rw [slice hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  exact fold fun x y => F ![t, √(1 - t ^ 2) * x, √(1 - t ^ 2) * y]

/-! ### Measurability and bounds -/

theorem meas_A : Measurable A := by
  unfold A; exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (Real.measurable_arctan.comp (by fun_prop)) measurable_const
theorem meas_M : Measurable M := by
  unfold M
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (measurable_const.sub (Real.measurable_arctan.comp (by fun_prop))) measurable_const)
theorem meas_U : Measurable U := by unfold U; exact measurable_const.sub (Real.measurable_arctan.comp (by fun_prop))
theorem meas_L {α : Type*} [MeasurableSpace α] {f g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => L (f x) (g x) (h x) := by
  unfold L; exact measurable_const.max ((hf.const_mul 2).min ((hg.const_mul 2).min ((hf.add hg).sub hh)))
theorem meas_H {α : Type*} [MeasurableSpace α] {f g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => H (f x) (g x) (h x) := by
  have k : Measurable fun x => Real.arctan (f x * g x / h x) := Real.measurable_arctan.comp ((hf.mul hg).div hh)
  exact (meas_L (meas_M.comp hf) (meas_M.comp hg) k).add (meas_L (meas_M.comp hf) (meas_M.comp hg) (measurable_const.sub k))

theorem L_le (U V h : ℝ) (hV : V ≤ Real.pi / 4) : L U V h ≤ Real.pi / 2 := by
  have := Real.pi_pos
  exact max_le (by linarith) ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
theorem H_nonneg (a b d : ℝ) : 0 ≤ H a b d := add_nonneg (L_nonneg _ _ _) (L_nonneg _ _ _)
theorem H_le (a b d : ℝ) : H a b d ≤ Real.pi := by
  have := L_le (M a) (M b) (Real.arctan (a * b / d)) (M_bounds b).2
  have := L_le (M a) (M b) (Real.pi / 2 - Real.arctan (a * b / d)) (M_bounds b).2
  unfold H; linarith
theorem A_bounds (s : ℝ) : 0 ≤ A s ∧ A s ≤ Real.pi / 2 := by
  have := Real.pi_pos
  unfold A; split_ifs
  · exact gamma_bounds (Real.sqrt_nonneg _)
  · exact ⟨le_rfl, by linarith⟩

theorem meas_ha : Measurable fun q : ℝ × ℝ => ha q.1 q.2 := by unfold ha; fun_prop
theorem meas_hb : Measurable fun q : ℝ × ℝ => hb q.1 q.2 := by unfold hb; fun_prop

/-- From an integral of a bounded function to the iterated integral with values in `[0, ∞]`. -/
theorem to_real {f : ℝ × ℝ → ℝ} (mf : Measurable f) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) (fs : volume s ≠ ∞) (ft : volume t ≠ ∞)
    {K : ℝ} (h0 : ∀ z, 0 ≤ f z) (hK : ∀ z, f z ≤ K) :
    ∫⁻ x in s, ∫⁻ y in t, ENNReal.ofReal (f (x, y)) = ENNReal.ofReal (∫ z in s ×ˢ t, f z) := by
  have fin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (s ×ˢ t)) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]; exact (ENNReal.mul_ne_top fs ft).lt_top⟩
  have int : Integrable f ((volume : Measure (ℝ × ℝ)).restrict (s ×ˢ t)) :=
    Integrable.of_bound mf.aestronglyMeasurable K (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]; exact hK z)
  rw [ofReal_integral_eq_lintegral_ofReal int (Filter.Eventually.of_forall h0), Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ mf.ennreal_ofReal.aemeasurable]

end GapIntegrals
