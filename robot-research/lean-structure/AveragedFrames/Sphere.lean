import FrameCover.Exists
import ManyInOneCap.Law
import AveragedFrames.Legendre
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The group of isometries, the uniform measure on the sphere, and the law of a height

`nu`: Haar probability on the compact group `U3` of all isometries of space; it is invariant from both sides.  `sg`: the law of `g u`, the same for every unit vector `u`.
`ball_eq`: means over the ball (`StarBases.sh`) are means for `sg`.  `law_abs`: `|q · y|` is uniform on `[0, 1]`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open TriangleRules
open FrameCover (U3)
open TenBases (ballMeasure)

namespace AveragedFrames

/-- The unit sphere. -/
abbrev S2 : Type := Metric.sphere (0 : E) 1

lemma S2.norm (p : S2) : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p

/-- The dot product of two points of the sphere. -/
noncomputable def dot (p q : S2) : ℝ := ⟪(p : E), (q : E)⟫_ℝ

lemma dot_comm (p q : S2) : dot p q = dot q p := real_inner_comm _ _
lemma dot_self (p : S2) : dot p p = 1 := by unfold dot; rw [real_inner_self_eq_norm_sq, p.norm]; norm_num
lemma abs_dot (p q : S2) : |dot p q| ≤ 1 := by
  have := abs_real_inner_le_norm (p : E) (q : E); rwa [p.norm, q.norm, one_mul] at this
lemma dot_mem (p q : S2) : dot p q ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_dot p q)
lemma dot_neg (p q : S2) : dot (-p) q = -dot p q := by unfold dot; simp
lemma dot_neg_right (p q : S2) : dot p (-q) = -dot p q := by unfold dot; simp

lemma dot_cont : Continuous fun z : S2 × S2 => dot z.1 z.2 := by unfold dot; fun_prop
@[fun_prop] lemma dot_cont_left (q : S2) : Continuous fun p => dot p q := by unfold dot; fun_prop
@[fun_prop] lemma dot_cont_right (p : S2) : Continuous fun q => dot p q := by unfold dot; fun_prop

/-- The action. -/
noncomputable def act (g : U3) (p : S2) : S2 := ⟨(g : E →L[ℝ] E) p, by
  rw [mem_sphere_zero_iff_norm]; exact (Unitary.norm_map g (p : E)).trans p.norm⟩

lemma act_mul (g h : U3) (p : S2) : act (g * h) p = act g (act h p) := rfl
lemma act_one (p : S2) : act 1 p = p := rfl
lemma act_neg (g : U3) (p : S2) : act g (-p) = -act g p := Subtype.ext (by simp [act])

lemma dot_act (g : U3) (p q : S2) : dot (act g p) (act g q) = dot p q := by
  have := (Unitary.linearIsometryEquiv g).inner_map_map (p : E) (q : E)
  exact this

lemma act_cont2 : Continuous fun z : U3 × S2 => act z.1 z.2 := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)

lemma act_cont (p : S2) : Continuous fun g => act g p := act_cont2.comp (Continuous.prodMk_left p)
lemma act_cont_right (g : U3) : Continuous (act g) := act_cont2.comp (Continuous.prodMk_right g)

/-- An isometry as an element of the group. -/
noncomputable def ofIso (R : E ≃ₗᵢ[ℝ] E) : U3 := Unitary.linearIsometryEquiv.symm R

lemma act_ofIso (R : E ≃ₗᵢ[ℝ] E) (p : S2) : ((act (ofIso R) p : S2) : E) = R p := by
  have : R = Unitary.linearIsometryEquiv (ofIso R) := (Unitary.linearIsometryEquiv.apply_symm_apply R).symm
  conv_rhs => rw [this]
  rfl

/-- The group moves every point of the sphere to every other. -/
lemma exists_act (p q : S2) : ∃ g : U3, act g p = q := by
  obtain ⟨b, hb⟩ := TenBases.exists_basis (p : E) p.norm
  obtain ⟨c, hc⟩ := TenBases.exists_basis (q : E) q.norm
  refine ⟨ofIso (b.equiv c (Equiv.refl _)), Subtype.ext ?_⟩
  rw [act_ofIso, ← hb, ← hc]; simp

/-! ### Haar measure -/

/-- Haar probability. -/
noncomputable def nu : Measure U3 := Measure.haarMeasure ⊤

instance : nu.IsHaarMeasure := inferInstanceAs (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts U3)).IsHaarMeasure

instance : IsProbabilityMeasure nu := ⟨by have := Measure.haarMeasure_self (G := U3) (K₀ := ⊤); simpa [nu] using this⟩

instance : nu.IsMulRightInvariant := ⟨fun g => by
  have hm : Measurable fun h : U3 => h * g := measurable_mul_const g
  have p : IsProbabilityMeasure (nu.map fun h => h * g) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h : (nu.map fun h => h * g).IsHaarMeasure := by
    have l : (nu.map fun h => h * g).IsMulLeftInvariant := ⟨fun k => by
      rw [Measure.map_map (measurable_const_mul k) hm]
      have : ((fun x => k * x) ∘ fun h => h * g) = (fun h => h * g) ∘ fun x => k * x := by funext x; simp [mul_assoc]
      rw [this, ← Measure.map_map hm (measurable_const_mul k), map_mul_left_eq_self]⟩
    exact Measure.isHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ (by simp) (by rw [measure_univ]; simp) (by rw [measure_univ]; simp)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- A fixed point of the sphere. -/
noncomputable def e0 : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- **The uniform probability on the sphere.** -/
noncomputable def sg : Measure S2 := nu.map fun g => act g e0

instance : IsProbabilityMeasure sg := (Measure.isProbabilityMeasure_map_iff (act_cont e0).measurable.aemeasurable).2 inferInstance

/-- The law of `g u` is the same for all `u`. -/
lemma law_act (u : S2) : nu.map (fun g => act g u) = sg := by
  obtain ⟨k, rfl⟩ := exists_act e0 u
  have : (fun g => act g (act k e0)) = (fun g => act g e0) ∘ fun g => g * k := by funext g; rw [Function.comp, act_mul]
  rw [this, ← Measure.map_map (act_cont e0).measurable (measurable_mul_const k), map_mul_right_eq_self]; rfl

lemma sg_act (k : U3) : sg.map (act k) = sg := by
  unfold sg
  rw [Measure.map_map (act_cont_right k).measurable (act_cont e0).measurable]
  have : (act k ∘ fun g => act g e0) = (fun g => act g e0) ∘ fun g => k * g := by funext g; rw [Function.comp, Function.comp, act_mul]
  rw [this, ← Measure.map_map (act_cont e0).measurable (measurable_const_mul k), map_mul_left_eq_self]

/-- **Bounded measurable functions.** -/
structure BM {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ M, ∀ p, |f p| ≤ M

section BM
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f h : α → ℝ}

lemma BM.int (hf : BM f) (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨M, hM⟩ := hf.bdd
  exact Integrable.of_bound hf.meas.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

lemma BM.mul (hf : BM f) (hh : BM h) : BM fun p => f p * h p := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨N, hN⟩ := hh.bdd
  refine ⟨hf.meas.mul hh.meas, M * N, fun p => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM p) (hN p) (abs_nonneg _) ((abs_nonneg _).trans (hM p))

lemma BM.add (hf : BM f) (hh : BM h) : BM fun p => f p + h p := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨N, hN⟩ := hh.bdd
  exact ⟨hf.meas.add hh.meas, M + N, fun p => (abs_add_le _ _).trans (add_le_add (hM p) (hN p))⟩

lemma BM.const (c : ℝ) : BM fun _ : α => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩
lemma BM.smul (c : ℝ) (hf : BM f) : BM fun p => c * f p := (BM.const c).mul hf
lemma BM.sub (hf : BM f) (hh : BM h) : BM fun p => f p - h p := by
  have := hf.add (hh.smul (-1)); simpa [sub_eq_add_neg] using this

lemma BM.sum {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (h : ∀ i ∈ s, BM (f i)) : BM fun p => ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BM.const (α := α) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma BM.comp (hf : BM f) {g : β → α} (hg : Measurable g) : BM fun p => f (g p) :=
  ⟨hf.meas.comp hg, hf.bdd.imp fun _ h p => h (g p)⟩

lemma BM.of_cont [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α] (h : Continuous f) : BM f := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := α)).exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.measurable, M, fun p => hM p trivial⟩

lemma BM.integral {f : α × β → ℝ} (hf : BM f) (μ : Measure β) [IsProbabilityMeasure μ] : BM fun p => ∫ q, f (p, q) ∂μ := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine ⟨(hf.meas.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable, M, fun p => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun q => f (p, q)) (C := M) (Filter.Eventually.of_forall fun q => hM (p, q))
  simpa using this

lemma BM.swap {f : α × β → ℝ} (hf : BM f) (μ : Measure α) (μ' : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    ∫ p, ∫ q, f (p, q) ∂μ' ∂μ = ∫ q, ∫ p, f (p, q) ∂μ ∂μ' := integral_integral_swap (hf.int _)

end BM

/-- A mean over the group is a mean over the sphere. -/
lemma int_act {f : S2 → ℝ} (hf : Measurable f) (u : S2) : ∫ g, f (act g u) ∂nu = ∫ p, f p ∂sg := by
  rw [← law_act u, integral_map (act_cont u).measurable.aemeasurable hf.aestronglyMeasurable]

lemma int_sg_act {f : S2 → ℝ} (hf : Measurable f) (k : U3) : ∫ p, f (act k p) ∂sg = ∫ p, f p ∂sg := by
  conv_rhs => rw [← sg_act k]
  rw [integral_map (act_cont_right k).measurable.aemeasurable hf.aestronglyMeasurable]

lemma int_nu_right {f : U3 → ℝ} (k : U3) : ∫ g, f (g * k) ∂nu = ∫ g, f g ∂nu := integral_mul_right_eq_self f k

/-- The point `-p`. -/
lemma int_neg {f : S2 → ℝ} (hf : Measurable f) : ∫ p, f (-p) ∂sg = ∫ p, f p ∂sg := by
  have h := int_sg_act hf (ofIso (LinearIsometryEquiv.neg ℝ))
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have : act (ofIso (LinearIsometryEquiv.neg ℝ)) p = -p := Subtype.ext (by rw [act_ofIso]; simp)
  simp only [this]

/-! ### The ball -/

/-- The point of the sphere in the direction of `q`. -/
noncomputable def dirn (q : E) : S2 := if h : q = 0 then e0 else ⟨‖q‖⁻¹ • q, by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- **Means over the ball of a function of the direction.** -/
theorem ball_eq {F : E → ℝ} (hF : BM F) (hom : ∀ (r : ℝ) (q : E), 0 < r → F (r • q) = F q) :
    (∫ q, F q ∂ballMeasure) / (4 / 3 * Real.pi) = ∫ p : S2, F p ∂sg := by
  have hπ := StarBases.ball_pos
  have m0 : ballMeasure ({0} : Set E) = 0 := le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
  have cA : Continuous fun z : U3 × E => (z.1 : E →L[ℝ] E) z.2 := (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd
  have hB : BM fun z : U3 × E => F ((z.1 : E →L[ℝ] E) z.2) := hF.comp cA.measurable
  have h1 : ∀ g : U3, ∫ q, F ((g : E →L[ℝ] E) q) ∂ballMeasure = ∫ q, F q ∂ballMeasure := fun g =>
    (ManyInOneCap.iso_preserving (Unitary.linearIsometryEquiv g)).integral_comp' (f := (Unitary.linearIsometryEquiv g).toHomeomorph.toMeasurableEquiv) F
  have h2 : ∫ g, ∫ q, F ((g : E →L[ℝ] E) q) ∂ballMeasure ∂nu = ∫ q, F q ∂ballMeasure := by
    simp only [h1]; simp
  have sw : ∫ g, ∫ q, F ((g : E →L[ℝ] E) q) ∂ballMeasure ∂nu = ∫ q, ∫ g, F ((g : E →L[ℝ] E) q) ∂nu ∂ballMeasure :=
    integral_integral_swap (hB.int _)
  have h3 : ∫ q, ∫ g, F ((g : E →L[ℝ] E) q) ∂nu ∂ballMeasure = ∫ _q : E, (∫ p : S2, F p ∂sg) ∂ballMeasure := by
    refine integral_congr_ae ?_
    have : ∀ᵐ q ∂ballMeasure, q ≠ 0 := by rw [ae_iff]; simpa using m0
    filter_upwards [this] with q hq
    have n0 := norm_pos_iff.2 hq
    rw [← int_act (f := fun p : S2 => F p) (hF.meas.comp measurable_subtype_coe) (dirn q)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have : ((act g (dirn q) : S2) : E) = ‖q‖⁻¹ • (g : E →L[ℝ] E) q := by
      unfold act dirn; rw [dite_eq_right hq]; simp
    simp only [this]
    exact (hom _ _ (inv_pos.2 n0)).symm
  rw [← h2, sw, h3, integral_const, smul_eq_mul]
  have : ballMeasure.real univ = 4 / 3 * Real.pi := by rw [measureReal_def, TenBases.ballMeasure_univ, ENNReal.toReal_ofReal hπ.le]
  rw [this]; field_simp

/-- **The height of a uniform point is uniform.** -/
theorem law_abs {f : ℝ → ℝ} (hf : BM f) (y : S2) : ∫ q, f |dot q y| ∂sg = ∫ t in (0 : ℝ)..1, f t := by
  have hπ := StarBases.ball_pos
  have h := ball_eq (F := fun q => f (ManyInOneCap.ht y q)) (hf.comp (ManyInOneCap.ht_meas _)) (fun r q hr => by
    congr 1; unfold ManyInOneCap.ht
    rw [real_inner_smul_left, norm_smul, abs_mul, Real.norm_eq_abs, mul_div_mul_left _ _ (abs_pos.2 hr.ne').ne'])
  have e : ∀ p : S2, ManyInOneCap.ht (y : E) (p : E) = |dot p y| := fun p => by unfold ManyInOneCap.ht dot; rw [p.norm, div_one]
  simp only [e] at h
  rw [← h, intervalIntegral.integral_of_le zero_le_one,
    ← integral_map (φ := ManyInOneCap.ht (y : E)) (ManyInOneCap.ht_meas _).aemeasurable hf.meas.aestronglyMeasurable, ManyInOneCap.law y.norm,
    integral_smul_measure, ENNReal.toReal_ofReal hπ.le, smul_eq_mul]
  field_simp

open Polynomial in
/-- **The law of the height for polynomials**, with sign. -/
theorem law_poly (f : ℝ[X]) (y : S2) : ∫ q, f.eval (dot q y) ∂sg = mean f := by
  have mono : ∀ k : ℕ, ∫ q, (dot q y) ^ k ∂sg = mean (X ^ k) := by
    intro k
    rw [mean_pow]
    split_ifs with h
    · have hb : BM fun t : ℝ => (max (-1) (min 1 t)) ^ k := ⟨by fun_prop, 1, fun t => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)⟩
      have := law_abs hb y
      have c1 : ∀ q : S2, (max (-1) (min 1 |dot q y|)) ^ k = dot q y ^ k := fun q => by
        rw [min_eq_right (abs_dot q y), max_eq_right (by linarith [abs_nonneg (dot q y)]), h.pow_abs]
      simp only [c1] at this
      rw [this]
      have : ∫ t in (0 : ℝ)..1, (max (-1) (min 1 t)) ^ k = ∫ t in (0 : ℝ)..1, t ^ k := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le zero_le_one] at ht
        beta_reduce
        rw [min_eq_right ht.2, max_eq_right (by linarith [ht.1])]
      rw [this, integral_pow]; simp
    · have := int_neg (f := fun q => dot q y ^ k) (by fun_prop)
      simp only [dot_neg, (Nat.not_even_iff_odd.1 h).neg_pow] at this
      rw [integral_neg] at this; linarith
  have e : ∀ t : ℝ, f.eval t = ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * t ^ k := fun t => eval_eq_sum_range t
  simp only [e]
  rw [integral_finsetSum _ fun k _ => (BM.of_cont (by fun_prop)).int _]
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow, mean_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, mono, mean_C_mul]

end AveragedFrames
