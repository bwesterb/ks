import ThirtyFiveContacts.Score

/-! # Height and azimuth are uniform and independent -/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open Classical TriangleRules

namespace ThirtyFiveContacts
open Polygon (Frame)
open PatternRule (dir)
open Independent (ht an measurable_ht measurable_an)

/-- The unit vector at height `t` and azimuth `s`. -/
noncomputable def pnt (a b c : E) (t s : ℝ) : E :=
  t • a + (√(1 - t ^ 2) * Real.cos s) • b + (√(1 - t ^ 2) * Real.sin s) • c

lemma measurable_pnt (a b c : E) : Measurable fun w : ℝ × ℝ => pnt a b c w.1 w.2 := by unfold pnt; fun_prop

lemma pnt_inner {a b c : E} (h : Frame a b c) (t s : ℝ) : ⟪pnt a b c t s, a⟫_ℝ = t ∧
    ⟪pnt a b c t s, b⟫_ℝ = √(1 - t ^ 2) * Real.cos s ∧ ⟪pnt a b c t s, c⟫_ℝ = √(1 - t ^ 2) * Real.sin s := by
  have aa := Polygon.inner_self_one h.na
  have bb := Polygon.inner_self_one h.nb
  have cc := Polygon.inner_self_one h.nc
  have ba := (real_inner_comm a b).trans h.ab
  have ca := (real_inner_comm a c).trans h.ac
  have cb := (real_inner_comm b c).trans h.bc
  unfold pnt
  simp only [inner_add_left, real_inner_smul_left, aa, bb, cc, ba, ca, cb, h.ab, h.ac, h.bc]
  refine ⟨by ring, by ring, by ring⟩

lemma frame_ne {a b c : E} (h : Frame a b c) : a ≠ 0 := by
  rintro rfl; have := h.na; simp at this

lemma plane_null {w : E} (hw : w ≠ 0) : dir {p : E | ⟪p, w⟫_ℝ = 0} = 0 := TakeOver.dir_ac (TakeOver.hyperplane_null hw)

/-- **The mean over all directions**, as an integral over height and azimuth. -/
theorem mean_dir {a b c : E} (h : Frame a b c) {g : E → ℝ≥0∞} (mg : Measurable g) (hg : ∀ (r : ℝ) p, r ≠ 0 → g (r • p) = g p) :
    ∫⁻ p, g p ∂dir = ENNReal.ofReal (1 / (2 * Real.pi)) *
      ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ s in Ioo (-Real.pi) Real.pi, g (pnt a b c t s) := by
  have hπ := Real.pi_pos
  have mm : Measurable fun p : E => (ht a p, an b c p) := (measurable_ht a).prodMk (measurable_an b c)
  let A : Set E := {p | 0 < ⟪p, a⟫_ℝ}
  have mA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have half : ∫⁻ p, g p ∂dir = 2 * ∫⁻ p in A, g p ∂dir := by
    have s1 := lintegral_add_compl (μ := dir) g mA
    have s2 : ∫⁻ p in Aᶜ, g p ∂dir = ∫⁻ p in {p : E | -p ∈ A}, g p ∂dir := by
      refine setLIntegral_congr ?_
      have : ∀ᵐ p ∂dir, ⟪p, a⟫_ℝ ≠ 0 := by rw [ae_iff]; simpa using plane_null (frame_ne h)
      filter_upwards [this] with p hp
      apply propext
      show ¬(0 < ⟪p, a⟫_ℝ) ↔ 0 < ⟪-p, a⟫_ℝ
      rw [inner_neg_left, not_lt, neg_pos]; exact ⟨fun h => lt_of_le_of_ne h hp, le_of_lt⟩
    have s3 : ∫⁻ p in {p : E | -p ∈ A}, g p ∂dir = ∫⁻ p in A, g p ∂dir := by
      have P := PatternRule.dir_preserving (LinearIsometryEquiv.neg ℝ (E := E))
      have e : ∀ p, g (-p) = g p := fun p => by rw [← neg_one_smul ℝ, hg _ _ (by norm_num)]
      have := P.setLIntegral_comp_preimage mA mg
      simpa [e, preimage] using this
    rw [← s1, s2, s3, two_mul]
  have cyl : ∫⁻ p in A, g p ∂dir = ENNReal.ofReal (1 / (4 * Real.pi)) *
      ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ s in Ioo (-Real.pi) Real.pi, g (pnt a b c t s) := by
    have mG : Measurable fun w : ℝ × ℝ => g (pnt a b c w.1 w.2) := mg.comp (measurable_pnt a b c)
    rw [setLIntegral_congr_fun mA (g := fun p => g (pnt a b c (ht a p) (an b c p))) fun p hp => ?_]
    · rw [← lintegral_map (f := fun w : ℝ × ℝ => g (pnt a b c w.1 w.2)) mG mm, OddCycleMean.map_cyl h, lintegral_smul_measure,
        smul_eq_mul, lintegral_prod _ mG.aemeasurable]
    · have p0 : p ≠ 0 := by rintro rfl; simp [A] at hp
      obtain ⟨e1, e2, e3⟩ := OddCycleMean.pt_eq h p0
      have : p = ‖p‖ • pnt a b c (ht a p) (an b c p) := by
        nth_rw 1 [frame_expand h p]
        unfold pnt; rw [e1, e2, e3, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      show g p = _
      nth_rw 1 [this]
      exact hg _ _ (norm_ne_zero_iff.2 p0)
  rw [half, cyl, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 2; field_simp; norm_num

lemma lintegral_one {α : Type*} [MeasurableSpace α] (μ : Measure α) {S : Set α} (mS : MeasurableSet S) :
    ∫⁻ a, S.indicator (fun _ => (1:ℝ≥0∞)) a ∂μ = μ S := lintegral_indicator_one mS

/-- **The spin is uniform**: a set of second vectors that is described by the azimuth alone. -/
theorem spin_dir {p b c : E} (h : Frame p b c) {S : Set E} (mS : MeasurableSet S) (hS : ∀ (r : ℝ) q, r ≠ 0 → (r • q ∈ S ↔ q ∈ S))
    {K : ℝ → Prop} (hK : ∀ t ∈ Ioo (0:ℝ) 1, ∀ θ, pnt p b c t θ ∈ S ↔ K θ) :
    dir S = ENNReal.ofReal (1 / (2 * Real.pi)) * volume {θ | θ ∈ Ioo (-Real.pi) Real.pi ∧ K θ} := by
  have mg : Measurable (S.indicator fun _ => (1:ℝ≥0∞)) := measurable_const.indicator mS
  have e := mean_dir h mg fun r q hr => by
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq, indicator_of_mem ((hS r q hr).2 hq)]
    · rw [indicator_of_notMem hq, indicator_of_notMem fun k => hq ((hS r q hr).1 k)]
  rw [lintegral_one _ mS] at e
  rw [e]; congr 1
  have i : ∀ t ∈ Ioo (0:ℝ) 1, ∫⁻ s in Ioo (-Real.pi) Real.pi, S.indicator (fun _ => (1:ℝ≥0∞)) (pnt p b c t s) =
      volume {θ | θ ∈ Ioo (-Real.pi) Real.pi ∧ K θ} := by
    intro t ht'
    have mK : MeasurableSet {θ | K θ} := by
      have : {θ | K θ} = (fun θ => pnt p b c t θ) ⁻¹' S := by ext θ; exact (hK t ht' θ).symm
      rw [this]; exact ((measurable_pnt p b c).comp (measurable_const.prodMk measurable_id)) mS
    have : ∀ s, S.indicator (fun _ => (1:ℝ≥0∞)) (pnt p b c t s) = {θ | K θ}.indicator (fun _ => 1) s := fun s => by
      by_cases k : K s
      · rw [indicator_of_mem ((hK t ht' s).2 k), indicator_of_mem (show s ∈ {θ | K θ} from k)]
      · rw [indicator_of_notMem fun q => k ((hK t ht' s).1 q), indicator_of_notMem (show s ∉ {θ | K θ} from k)]
    simp only [this]
    rw [lintegral_one _ mK, Measure.restrict_apply mK]
    congr 1; ext θ; exact and_comm
  rw [setLIntegral_congr_fun measurableSet_Ioo i]
  simp

end ThirtyFiveContacts
