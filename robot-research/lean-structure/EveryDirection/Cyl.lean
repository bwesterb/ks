import OddCycleMean.Sphere
import OverlapIslands.Area

/-!
# Integrals over a cap in height and azimuth

`cap_cyl`: `x` a unit vector, `f` an even function that is `Φ(height, azimuth)` with `Φ` continuous: the integral of
`f` over the directions with `|q·x| > τ` is the iterated integral of `Φ`.  `az`: the integral over the azimuth of
`(A + B cos u)²ⁿ`.  `cap_pow`: the integral of `(p·q)²ⁿ` over a cap.
-/

open MeasureTheory Set TriangleRules
open Polygon StarBases PatternRule
open scoped InnerProductSpace ENNReal

namespace EveryDirection

open Independent (ht an measurable_ht measurable_an)
open OddCycleMean (map_cyl pt_eq dir_ne)

/-- The directions `q` with `|q·x| > τ |q|` (for a unit vector `x`). -/
def capT (τ : ℝ) (x : E) : Set E := {q | τ ^ 2 * ‖q‖ ^ 2 < ⟪q, x⟫_ℝ ^ 2}

lemma measurable_capT (τ : ℝ) (x : E) : MeasurableSet (capT τ x) :=
  (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

theorem cap_cyl {a b c : E} (h : Frame a b c) {f : E → ℝ} (ev : ∀ p, f (-p) = f p) {Φ : ℝ × ℝ → ℝ}
    (cΦ : Continuous Φ) (hf : ∀ p, 0 < ⟪p, a⟫_ℝ → f p = Φ (ht a p, an b c p)) {τ : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1) :
    ∫ p in capT τ a, f p ∂dir = 1 / (2 * Real.pi) * ∫ z in τ..1, ∫ u in (-Real.pi)..Real.pi, Φ (z, u) := by
  have hπ := Real.pi_pos
  have mm : Measurable fun p : E => (ht a p, an b c p) := (measurable_ht a).prodMk (measurable_an b c)
  let A : Set E := {p | 0 < ⟪p, a⟫_ℝ}
  have mA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  let S : Set E := {p | τ < ht a p} ∩ A
  have mS : MeasurableSet S := (measurableSet_lt measurable_const (measurable_ht a)).inter mA
  have mN : MeasurableSet {p : E | -p ∈ S} := measurable_neg mS
  have e : ∀ p : E, 0 < ⟪p, a⟫_ℝ → (τ < ht a p ↔ τ ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2) := by
    intro p hp
    have np : 0 < ‖p‖ := norm_pos_iff.2 (by rintro rfl; simp at hp)
    unfold ht
    rw [lt_div_iff₀ np, ← mul_pow, pow_lt_pow_iff_left₀ (by positivity) hp.le two_ne_zero]
  have u : capT τ a = S ∪ {p | -p ∈ S} := by
    ext p
    simp only [capT, S, A, mem_union, mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h
      rcases lt_trichotomy ⟪p, a⟫_ℝ 0 with h' | h' | h'
      · have q : 0 < ⟪-p, a⟫_ℝ := by rw [inner_neg_left]; linarith
        exact Or.inr ⟨(e _ q).2 (by rwa [norm_neg, inner_neg_left, neg_sq]), q⟩
      · rw [h'] at h; nlinarith [mul_nonneg (sq_nonneg τ) (sq_nonneg ‖p‖)]
      · exact Or.inl ⟨(e p h').2 h, h'⟩
    · rintro (⟨h2, h1⟩ | ⟨h2, h1⟩)
      · exact (e p h1).1 h2
      · have := (e _ h1).1 h2; rwa [norm_neg, inner_neg_left, neg_sq] at this
  have d : Disjoint S {p | -p ∈ S} := disjoint_left.2 fun p h h' => by
    have h1 : 0 < ⟪-p, a⟫_ℝ := h'.2
    have h2 : 0 < ⟪p, a⟫_ℝ := h.2
    rw [inner_neg_left] at h1; linarith
  -- the law of (height, azimuth)
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))
  have hν : (dir.restrict A).map (fun p => (ht a p, an b c p)) = ENNReal.ofReal (1 / (4 * Real.pi)) • ν := map_cyl h
  have iν : Integrable Φ ν := by
    have : ν = volume.restrict (Ioo (0:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [this]
    exact (cΦ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have iA : IntegrableOn f A dir := by
    have k : Integrable Φ ((dir.restrict A).map fun p => (ht a p, an b c p)) := by
      rw [hν]; exact iν.smul_measure ENNReal.ofReal_ne_top
    refine (integrableOn_congr_fun (fun p hp => hf p hp) mA).2 ?_
    exact k.comp_measurable mm
  have iS : IntegrableOn f S dir := iA.mono_set inter_subset_right
  have P := dir_preserving (LinearIsometryEquiv.neg ℝ (E := E))
  have emb : MeasurableEmbedding (LinearIsometryEquiv.neg ℝ (E := E)) :=
    (LinearIsometryEquiv.neg ℝ (E := E)).toHomeomorph.measurableEmbedding
  have e2 : ∫ p in {p : E | -p ∈ S}, f p ∂dir = ∫ p in S, f p ∂dir := by
    have := P.setIntegral_preimage_emb emb f S
    simpa [ev, preimage] using this
  have iN : IntegrableOn f {p : E | -p ∈ S} dir := by
    have := (P.integrableOn_comp_preimage emb (f := f) (s := S)).2 iS
    have e3 : f ∘ (LinearIsometryEquiv.neg ℝ (E := E)) = f := by funext p; simp [ev]
    rw [e3] at this; exact this
  have half : ∫ p in S, f p ∂dir = 1 / (4 * Real.pi) * ∫ z in τ..1, ∫ u in (-Real.pi)..Real.pi, Φ (z, u) := by
    have h1 := setIntegral_map (μ := dir.restrict A) (g := fun p => (ht a p, an b c p)) (f := Φ) (s := {q | τ < q.1})
      (measurableSet_lt measurable_const measurable_fst) cΦ.aestronglyMeasurable mm.aemeasurable
    have e4 : ∫ p in S, f p ∂dir = ∫ p in (fun p => (ht a p, an b c p)) ⁻¹' {q | τ < q.1}, Φ (ht a p, an b c p) ∂dir.restrict A := by
      rw [Measure.restrict_restrict (mm (measurableSet_lt measurable_const measurable_fst))]
      exact setIntegral_congr_fun mS fun p hp => hf p hp.2
    rw [e4, ← h1, hν, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    congr 1
    have e5 : ν.restrict {q | τ < q.1} = (volume.restrict (Ioo τ 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
      have : {q : ℝ × ℝ | τ < q.1} = Ioi τ ×ˢ univ := by ext q; simp
      rw [this, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioi]
      congr 2; ext z; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩
    have iν' := iν.mono_measure (Measure.restrict_le_self (s := {q : ℝ × ℝ | τ < q.1}))
    rw [e5] at iν' ⊢
    rw [integral_prod _ iν', intervalIntegral.integral_of_le t1, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only []
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  rw [u, setIntegral_union d mN iS iN, e2, half]; field_simp; ring

/-! ### The azimuth -/

/-- The mean of `cosᵐ`. -/
def wq : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | m + 2 => (m + 1) / (m + 2) * wq m

lemma int_cos (m : ℕ) : ∫ u in (-Real.pi)..Real.pi, Real.cos u ^ m = 2 * Real.pi * wq m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [wq]; ring
  | one => simp [wq]
  | more m ih _ => rw [integral_cos_pow, ih]; simp [wq]; ring

lemma wq_odd (k : ℕ) : wq (2 * k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, wq, ih, mul_zero]

lemma sum_even (f : ℕ → ℝ) (hf : ∀ k, f (2 * k + 1) = 0) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 1), f j = ∑ k ∈ Finset.range (n + 1), f (2 * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, hf,
      Finset.sum_range_succ (n := n + 1)]; simp; rfl

/-- **The integral over the azimuth.** -/
lemma az (A B : ℝ) (n : ℕ) : ∫ u in (-Real.pi)..Real.pi, (A + B * Real.cos u) ^ (2 * n) =
    2 * Real.pi * ∑ k ∈ Finset.range (n + 1), ((2 * n).choose (2 * k) * wq (2 * k) : ℚ) * ((A ^ 2) ^ (n - k) * (B ^ 2) ^ k) := by
  have e : ∀ u, (A + B * Real.cos u) ^ (2 * n) = ∑ j ∈ Finset.range (2 * n + 1),
      B ^ j * A ^ (2 * n - j) * (2 * n).choose j * Real.cos u ^ j := fun u => by
    rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun j _ => (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, int_cos]
  rw [sum_even _ (fun k => by rw [wq_odd]; simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show 2 * n - 2 * k = 2 * (n - k) by omega, pow_mul, pow_mul]; push_cast; ring

/-- `∫ z²ᵐ (1 - z²)ᵏ` over `[τ, 1]`. -/
noncomputable def II (τ : ℝ) (m k : ℕ) : ℝ := ∫ z in τ..1, (z ^ 2) ^ m * (1 - z ^ 2) ^ k

/-- A frame with first axis `x` and with `p` in the plane of the first two. -/
lemma exists_frame (x p : E) (hx : ‖x‖ = 1) (hp : ‖p‖ = 1) : ∃ b c : E, Frame x b c ∧ ⟪p, c⟫_ℝ = 0 ∧
    ⟪p, b⟫_ℝ ^ 2 = 1 - ⟪p, x⟫_ℝ ^ 2 := by
  obtain ⟨c, nc, hcx, hcp⟩ : ∃ c : E, ‖c‖ = 1 ∧ ⟪c, x⟫_ℝ = 0 ∧ ⟪c, p⟫_ℝ = 0 := by
    let K := Submodule.span ℝ ({x, p} : Set E)
    have h1 : Module.finrank ℝ K ≤ 2 := (finrank_span_le_card ({x, p} : Set E)).trans (by
      rw [toFinset_insert, toFinset_singleton]; exact Finset.card_le_two)
    have h2 := K.finrank_add_finrank_orthogonal
    have h3 : Module.finrank ℝ E = 3 := by simp
    have : 0 < Module.finrank ℝ Kᗮ := by omega
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 this
    have v0 : (v : E) ≠ 0 := fun h => hv (Subtype.ext h)
    have o := (Submodule.mem_orthogonal' _ _).1 v.2
    refine ⟨un v, norm_un v0, ?_, ?_⟩ <;> unfold un <;> rw [inner_smul_left, o _ (Submodule.subset_span (by simp)), mul_zero]
  obtain ⟨b, nb, hbx, hbc⟩ : ∃ b : E, ‖b‖ = 1 ∧ ⟪b, x⟫_ℝ = 0 ∧ ⟪b, c⟫_ℝ = 0 := by
    let K := Submodule.span ℝ ({x, c} : Set E)
    have h1 : Module.finrank ℝ K ≤ 2 := (finrank_span_le_card ({x, c} : Set E)).trans (by
      rw [toFinset_insert, toFinset_singleton]; exact Finset.card_le_two)
    have h2 := K.finrank_add_finrank_orthogonal
    have h3 : Module.finrank ℝ E = 3 := by simp
    have : 0 < Module.finrank ℝ Kᗮ := by omega
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 this
    have v0 : (v : E) ≠ 0 := fun h => hv (Subtype.ext h)
    have o := (Submodule.mem_orthogonal' _ _).1 v.2
    refine ⟨un v, norm_un v0, ?_, ?_⟩ <;> unfold un <;> rw [inner_smul_left, o _ (Submodule.subset_span (by simp)), mul_zero]
  have h : Frame x b c := ⟨hx, nb, nc, by rw [real_inner_comm]; exact hbx, by rw [real_inner_comm]; exact hcx, hbc⟩
  have hpc : ⟪p, c⟫_ℝ = 0 := by rw [real_inner_comm]; exact hcp
  refine ⟨b, c, h, hpc, ?_⟩
  have := h.norm_sq p
  rw [hp, hpc] at this; linarith

/-- **`(p·q)²ⁿ` over the cap of `x`**, `s = (p·x)²`. -/
theorem cap_pow {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1) (n : ℕ) {τ : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1) :
    ∫ q in capT τ x, (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ^ n ∂dir =
      ∑ k ∈ Finset.range (n + 1), ((2 * n).choose (2 * k) * wq (2 * k) : ℚ) *
        ((⟪p, x⟫_ℝ ^ 2) ^ (n - k) * (1 - ⟪p, x⟫_ℝ ^ 2) ^ k * II τ (n - k) k) := by
  have hπ := Real.pi_pos
  obtain ⟨b, c, h, pc, pb⟩ := exists_frame x p hx hp
  rw [cap_cyl h (f := fun q => (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ^ n) (fun q => by simp)
    (Φ := fun w => (⟪p, x⟫_ℝ * w.1 + ⟪p, b⟫_ℝ * √(1 - w.1 ^ 2) * Real.cos w.2) ^ (2 * n)) (by fun_prop) ?_ t0 t1]
  · simp only [az]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul,
      intervalIntegral.integral_congr (g := fun z => ∑ k ∈ Finset.range (n + 1), (((2 * n).choose (2 * k) * wq (2 * k) : ℚ) *
        ((⟪p, x⟫_ℝ ^ 2) ^ (n - k) * (1 - ⟪p, x⟫_ℝ ^ 2) ^ k)) * ((z ^ 2) ^ (n - k) * (1 - z ^ 2) ^ k))]
    · rw [intervalIntegral.integral_finsetSum fun j _ => (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]; unfold II; ring
    · intro z hz
      rw [uIcc_of_le t1] at hz
      refine Finset.sum_congr rfl fun k _ => ?_
      have : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      simp only [mul_pow, Real.sq_sqrt this, pb]; ring
  · intro q hq
    have q0 : q ≠ 0 := by rintro rfl; simp at hq
    have nq := norm_pos_iff.2 q0
    obtain ⟨e1, e2, e3⟩ := pt_eq h q0
    have f := norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p q
    rw [pc, zero_mul, add_zero, e1, e2] at f
    simp only []
    rw [pow_mul, f]; congr 1; field_simp

end EveryDirection
