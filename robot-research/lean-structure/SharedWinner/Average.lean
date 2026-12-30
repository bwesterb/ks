import SharedWinner.Circle
import Mates.Area
import PatternRule.Pairs

/-!
# Turning round a ray, and Archimedes

`share_le`: the share of the directions at which the ray `a` wins one of the bases at the azimuths
`Φ` and is beaten by one of the rays at the azimuths `Θ` is at most an integral over the height
`z = |cos (angle to a)|`, uniform on `[0, 1]`, of a bound for the circle at that height.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace SharedWinner

open TriangleRules (E)
open StarBases PatternRule Polygon Mates

/-- `a` wins a base with horizontal rays at `φ, φ + π/2` and is beaten by a ray at `t`. -/
def Loss {ι κ : Type*} (a b c : E) (Φ : ι → ℝ) (Θ : κ → ℝ) : Set E :=
  {p | (∃ i, ⟪p, at' b c (Φ i)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
      ⟪p, at' b c (Φ i + Real.pi / 2)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
    ∃ k, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c (Θ k)⟫_ℝ ^ 2}

/-- The height. -/
noncomputable def ht (a p : E) : ℝ := |⟪p, a⟫_ℝ| / ‖p‖

/-- Half the length of the arc on which a horizontal ray beats the vertical one, at height `z`. -/
noncomputable def eta (z : ℝ) : ℝ := Real.arctan (√(1 - 2 * z ^ 2) / z)

/-! ### The height is uniform -/

lemma measurable_ht (a : E) : Measurable (ht a) := by unfold ht; fun_prop

lemma ht_mem {a : E} (ha : ‖a‖ = 1) (p : E) : 0 ≤ ht a p ∧ ht a p ≤ 1 := by
  refine ⟨by unfold ht; positivity, div_le_one_of_le₀ ?_ (norm_nonneg _)⟩
  simpa [ha] using abs_real_inner_le_norm p a

lemma map_ht {a : E} (ha : ‖a‖ = 1) : dir.map (ht a) = volume.restrict (Icc 0 1) := by
  have : IsProbabilityMeasure (dir.map (ht a)) :=
    ⟨by rw [Measure.map_apply (measurable_ht a) MeasurableSet.univ]; simp⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply (measurable_ht a) measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with h0 | h0
  · have e1 : ht a ⁻¹' Iic t = ∅ := by
      ext p; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact h0.trans_le (ht_mem ha p).1
    have e2 : Iic t ∩ Icc (0:ℝ) 1 = ∅ := by
      ext p; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩; linarith
    rw [e1, e2]; simp
  rcases le_or_gt 1 t with h1 | h1
  · have e1 : ht a ⁻¹' Iic t = univ := by
      ext p; simpa using (ht_mem ha p).2.trans h1
    have e2 : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 1 := inter_eq_right.2 fun p hp => hp.2.trans h1
    rw [e1, e2]; simp
  have e2 : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 t := by
    ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨h', h, by linarith⟩
  rw [e2, Real.volume_Icc, sub_zero]
  have key : dir.real (ht a ⁻¹' Iic t) = t := by
    rcases h0.eq_or_lt with rfl | h0
    · refine le_antisymm ?_ measureReal_nonneg
      rw [dir_real]
      refine (sh_mono (B := {p | ⟪p, a⟫_ℝ = 0}) fun p hp => ?_).trans
        (sh_plane (ne_zero_of_one ha)).le
      have hp : |⟪p, a⟫_ℝ| / ‖p‖ ≤ 0 := hp
      by_cases h : p = 0
      · simp [h]
      have h := norm_pos_iff.2 h
      rw [div_le_iff₀ h, zero_mul] at hp
      exact abs_nonpos_iff.1 hp
    · have e : ht a ⁻¹' Iic t = {p | t ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2}ᶜ := by
        ext p
        simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_ofPred_eq, not_lt, ht]
        by_cases h : p = 0
        · simp [h, h0.le]
        have h := norm_pos_iff.2 h
        rw [div_le_iff₀ h, ← mul_pow, ← sq_abs ⟪p, a⟫_ℝ]
        exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).symm
      have m : MeasurableSet {p : E | t ^ 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2} :=
        measurableSet_lt (by fun_prop) (by fun_prop)
      rw [e, dir_real, sh_compl m, sh_cone (t ^ 2) (by positivity) (by nlinarith) a ha,
        Real.sqrt_sq h0.le]; ring
  exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans (congrArg _ key)

/-! ### Turning -/

lemma inner_refl_at {a b c : E} (h : Frame a b c) (p : E) (τ φ : ℝ) :
    ⟪refl (at' b c (τ / 2)) p, at' b c φ⟫_ℝ = -⟪p, at' b c (τ - φ)⟫_ℝ := by
  have n := (h.turn (τ / 2)).nb
  have e : at' b c φ = Real.cos (φ - τ / 2) • at' b c (τ / 2) +
      Real.sin (φ - τ / 2) • at' b c (τ / 2 + Real.pi / 2) := by
    simp only [at', Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, smul_add, smul_smul]
    have h1 : Real.cos φ = Real.cos (φ - τ / 2) * Real.cos (τ / 2) -
        Real.sin (φ - τ / 2) * Real.sin (τ / 2) := by rw [← Real.cos_add]; ring_nf
    have h2 : Real.sin φ = Real.sin (φ - τ / 2) * Real.cos (τ / 2) +
        Real.cos (φ - τ / 2) * Real.sin (τ / 2) := by rw [← Real.sin_add]; ring_nf
    rw [h1, h2]; module
  have e' : at' b c (τ - φ) = Real.cos (φ - τ / 2) • at' b c (τ / 2) -
      Real.sin (φ - τ / 2) • at' b c (τ / 2 + Real.pi / 2) := by
    simp only [at', Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, smul_add, smul_smul]
    have h1 : Real.cos (τ - φ) = Real.cos (φ - τ / 2) * Real.cos (τ / 2) +
        Real.sin (φ - τ / 2) * Real.sin (τ / 2) := by
      rw [← Real.cos_sub, ← Real.cos_neg]; ring_nf
    have h2 : Real.sin (τ - φ) = -Real.sin (φ - τ / 2) * Real.cos (τ / 2) +
        Real.cos (φ - τ / 2) * Real.sin (τ / 2) := by
      have := Real.sin_sub (τ / 2) (φ - τ / 2)
      rw [show τ / 2 - (φ - τ / 2) = τ - φ by ring] at this; rw [this]; ring
    rw [h1, h2]; module
  rw [inner_refl, e, map_add, map_smul, map_smul, refl_self, refl_orth (h.turn (τ / 2)).bc, e',
    inner_add_right, inner_sub_right]
  simp only [inner_smul_right, inner_neg_right]; ring

lemma inner_refl_pole {a b c : E} (h : Frame a b c) (p : E) (τ : ℝ) :
    ⟪refl (at' b c τ) p, a⟫_ℝ = ⟪p, a⟫_ℝ := by
  rw [inner_refl, refl_orth]
  rw [real_inner_comm]; exact (h.turn τ).ab

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a b c : E}

/-- The pairs direction and turn. -/
def Pairs (a b c : E) (Φ : ι → ℝ) (Θ : κ → ℝ) : Set (E × ℝ) :=
  {q | (∃ i, ⟪q.1, at' b c (q.2 - Φ i)⟫_ℝ ^ 2 < ⟪q.1, a⟫_ℝ ^ 2 ∧
      ⟪q.1, at' b c (q.2 - (Φ i + Real.pi / 2))⟫_ℝ ^ 2 < ⟪q.1, a⟫_ℝ ^ 2) ∧
    ∃ k, ⟪q.1, a⟫_ℝ ^ 2 < ⟪q.1, at' b c (q.2 - Θ k)⟫_ℝ ^ 2}

lemma measurable_Pairs (Φ : ι → ℝ) (Θ : κ → ℝ) : MeasurableSet (Pairs a b c Φ Θ) := by
  have h : ∀ φ : ℝ, Continuous fun q : E × ℝ => ⟪q.1, at' b c (q.2 - φ)⟫_ℝ ^ 2 := by
    intro φ; unfold at'; fun_prop
  have h' : Continuous fun q : E × ℝ => ⟪q.1, a⟫_ℝ ^ 2 := by fun_prop
  unfold Pairs
  simp only [ofPred_and, ofPred_exists]
  exact (MeasurableSet.iUnion fun i => (measurableSet_lt (h _).measurable h'.measurable).inter
    (measurableSet_lt (h _).measurable h'.measurable)).inter
    (MeasurableSet.iUnion fun k => measurableSet_lt h'.measurable (h _).measurable)

/-- Averaging over the turns. -/
lemma turn_average (h : Frame a b c) (Φ : ι → ℝ) (Θ : κ → ℝ) :
    ENNReal.ofReal Real.pi * dir (Loss a b c Φ Θ) =
      ∫⁻ p, volume.restrict (Ioc 0 Real.pi) {τ | (p, τ) ∈ Pairs a b c Φ Θ} ∂dir := by
  have m := measurable_Pairs (a := a) (b := b) (c := c) Φ Θ
  have e : ∀ τ : ℝ, dir {p | (p, τ) ∈ Pairs a b c Φ Θ} = dir (Loss a b c Φ Θ) := by
    intro τ
    have mL : MeasurableSet (Loss a b c Φ Θ) := by
      unfold Loss
      simp only [ofPred_and, ofPred_exists]
      exact (MeasurableSet.iUnion fun i => (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))).inter
        (MeasurableSet.iUnion fun k => measurableSet_lt (by fun_prop) (by fun_prop))
    rw [← (dir_preserving (refl (at' b c (τ / 2)))).measure_preimage mL.nullMeasurableSet]
    congr 1; ext p
    simp only [Pairs, Loss, mem_ofPred_eq, mem_preimage, inner_refl_at h, inner_refl_pole h, neg_sq]
  have h1 := Measure.prod_apply (μ := dir) (ν := volume.restrict (Ioc 0 Real.pi)) m
  have h2 := Measure.prod_apply_symm (μ := dir) (ν := volume.restrict (Ioc 0 Real.pi)) m
  rw [h1] at h2
  refine Eq.trans ?_ h2.symm
  have : ∀ τ : ℝ, dir ((fun p => (p, τ)) ⁻¹' Pairs a b c Φ Θ) = dir (Loss a b c Φ Θ) := e
  simp only [this, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact mul_comm _ _

/-! ### One direction -/

lemma norm_sq' {a b c : E} (h : Frame a b c) (p : E) :
    ‖p‖ ^ 2 = ⟪p, a⟫_ℝ ^ 2 + ⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2 := by
  have := norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p p
  rw [real_inner_self_eq_norm_sq] at this; rw [this]; ring

lemma eta_cos {z : ℝ} (h0 : 0 < z) (h1 : 2 * z ^ 2 ≤ 1) :
    Real.cos (eta z) ^ 2 * (1 - z ^ 2) = z ^ 2 := by
  have h2 : (0:ℝ) < 1 - z ^ 2 := by nlinarith
  rw [eta, Real.cos_sq_arctan, div_pow, Real.sq_sqrt (by linarith)]
  have : z ^ 2 + (1 - 2 * z ^ 2) = 1 - z ^ 2 := by ring
  field_simp
  rw [this]; field_simp

lemma eta_nonneg {z : ℝ} (h0 : 0 < z) : 0 ≤ eta z := Real.arctan_nonneg.2 (by positivity)

lemma eta_le {z : ℝ} (h0 : 0 < z) (h1 : 1 ≤ 3 * z ^ 2) : eta z ≤ Real.pi / 4 := by
  rw [eta, ← Real.arctan_one]
  refine Real.arctan_strictMono.monotone ((div_le_one h0).2 (Real.sqrt_le_iff.2 ⟨h0.le, by linarith⟩))

omit [Fintype ι] [Fintype κ] in
lemma fibre (h : Frame a b c) (Φ : ι → ℝ) (Θ : κ → ℝ) {p : E} (hp : p ≠ 0) {τ : ℝ}
    (hτ : (p, τ) ∈ Pairs a b c Φ Θ) : 1 < 3 * ht a p ^ 2 ∧ 2 * ht a p ^ 2 < 1 ∧ 0 < ht a p := by
  obtain ⟨⟨i, h1, h2⟩, k, h3⟩ := hτ
  have n := norm_pos_iff.2 hp
  have s1 := norm_sq' (h.turn (τ - (Φ i + Real.pi / 2))) p
  have s2 := norm_sq' (h.turn (τ - Θ k)) p
  rw [show τ - (Φ i + Real.pi / 2) + Real.pi / 2 = τ - Φ i by ring] at s1
  have e : ht a p ^ 2 = ⟪p, a⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by rw [ht, div_pow, sq_abs]
  dsimp only at h1 h2 h3
  have g1 : 1 < 3 * ht a p ^ 2 := by
    rw [e, ← mul_div_assoc, lt_div_iff₀ (by positivity)]; linarith
  refine ⟨g1, ?_, ?_⟩
  · rw [e, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ⟪p, at' b c (τ - Θ k + Real.pi / 2)⟫_ℝ]
  · refine lt_of_le_of_ne (by unfold ht; positivity) fun h => ?_
    rw [← h] at g1; norm_num at g1

/-- For a fixed direction the turns at which `a` wins and is beaten are a turned `Good`. -/
lemma fibre_vol (h : Frame a b c) (Φ : ι → ℝ) (Θ : κ → ℝ) {p : E} (hp : p ≠ 0)
    (h1 : 1 < 3 * ht a p ^ 2) (h2 : 2 * ht a p ^ 2 < 1) (h0 : 0 < ht a p) :
    volume.restrict (Ioc 0 Real.pi) {τ | (p, τ) ∈ Pairs a b c Φ Θ} ≤
      ENNReal.ofReal (volume.real (Good (eta (ht a p)) Φ Θ)) := by
  have hπ := Real.pi_pos
  set z := ht a p with hz
  have n := norm_pos_iff.2 hp
  have e0 := eta_nonneg h0
  have e1 := eta_le h0 h1.le
  have ec := eta_cos h0 h2.le
  have cpos : 0 ≤ Real.cos (eta z) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith) (by linarith)
  have hz2 : ⟪p, a⟫_ℝ ^ 2 = z ^ 2 * ‖p‖ ^ 2 := by
    rw [hz, ht, div_pow, sq_abs]; field_simp
  -- polar coordinates of the horizontal part
  set w : ℂ := ⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ with hw
  set α := Complex.arg w with hα
  have b1 : ⟪p, b⟫_ℝ = ‖w‖ * Real.cos α := (Complex.norm_mul_cos_arg w).symm
  have c1 : ⟪p, c⟫_ℝ = ‖w‖ * Real.sin α := (Complex.norm_mul_sin_arg w).symm
  have sq := norm_sq' h p
  have r2 : ‖w‖ ^ 2 = (1 - z ^ 2) * ‖p‖ ^ 2 := by
    have := Real.sin_sq_add_cos_sq α
    have : ‖w‖ ^ 2 = ⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2 := by
      rw [b1, c1]; linear_combination -‖w‖ ^ 2 * this
    rw [this]; linarith
  have rpos : 0 < ‖w‖ ^ 2 := by rw [r2]; exact mul_pos (by nlinarith) (by positivity)
  have in1 : ∀ t : ℝ, ⟪p, at' b c t⟫_ℝ ^ 2 = ‖w‖ ^ 2 * Real.cos (t - α) ^ 2 := by
    intro t; rw [inner_at, b1, c1, Real.cos_sub]; ring
  have in2 : ⟪p, a⟫_ℝ ^ 2 = ‖w‖ ^ 2 * Real.cos (eta z) ^ 2 := by
    rw [hz2, r2]; linear_combination -‖p‖ ^ 2 * ec
  have beat : ∀ τ φ : ℝ, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c (τ - φ)⟫_ℝ ^ 2 ↔
      ((τ - α : ℝ) : C) ∈ Bt (eta z) φ := by
    intro τ φ
    rw [mem_Bt e0 (by linarith), in1, in2, mul_lt_mul_iff_right₀ rpos, sq_lt_sq, abs_of_nonneg cpos,
      show τ - φ - α = τ - α - φ by ring]
  have m : MeasurableSet {τ : ℝ | (p, τ) ∈ Pairs a b c Φ Θ} :=
    measurable_prodMk_left (measurable_Pairs Φ Θ)
  -- measurable hull of the arcs
  obtain ⟨S, hS, mS, vS⟩ := exists_measurable_superset volume (Good (eta z) Φ Θ)
  have sub : {τ : ℝ | (p, τ) ∈ Pairs a b c Φ Θ} ⊆
      (fun τ : ℝ => (τ : C)) ⁻¹' ((fun y : C => y - (α : C)) ⁻¹' S) := by
    rintro τ ⟨⟨i, h3, h4⟩, k, h5⟩
    refine hS ?_
    show ((τ : C) - (α : C)) ∈ Good (eta z) Φ Θ
    rw [← AddCircle.coe_sub]
    exact ⟨⟨i, fun h => lt_asymm h3 ((beat _ _).2 h), fun h => lt_asymm h4 ((beat _ _).2 h)⟩,
      k, (beat _ _).1 h5⟩
  have mp := AddCircle.measurePreserving_mk Real.pi 0
  rw [zero_add] at mp
  have mp2 := measurePreserving_sub_right (volume : Measure C) (α : C)
  refine (measure_mono sub).trans ?_
  rw [mp.measure_preimage (mp2.measurable mS).nullMeasurableSet,
    mp2.measure_preimage mS.nullMeasurableSet, vS, ofReal_measureReal]

/-! ### The integral over the height -/

/-- **The one-dimensional bound.** -/
theorem share_le (h : Frame a b c) (Φ : ι → ℝ) (Θ : κ → ℝ) {n : ℕ} (lo hi : Fin n → ℝ)
    (g : Fin n → ℝ → ℝ) (l1 : ∀ i, lo i ≤ hi i)
    (gc : ∀ i, ContinuousOn (g i) (Icc (lo i) (hi i)))
    (g0 : ∀ i, ∀ z ∈ Icc (lo i) (hi i), 0 ≤ g i z)
    (H : ∀ z, 0 < z → 1 < 3 * z ^ 2 → 2 * z ^ 2 < 1 →
      ∃ i, z ∈ Icc (lo i) (hi i) ∧ volume.real (Good (eta z) Φ Θ) ≤ g i z) :
    Real.pi * dir.real (Loss a b c Φ Θ) ≤ ∑ i, ∫ z in (lo i)..(hi i), g i z := by
  have hπ := Real.pi_pos
  let G : ℝ → ℝ≥0∞ := fun z => ∑ i, (Icc (lo i) (hi i)).indicator (fun z => ENNReal.ofReal (g i z)) z
  have mg : ∀ i, Measurable ((Icc (lo i) (hi i)).indicator fun z => ENNReal.ofReal (g i z)) := by
    intro i
    have : ContinuousOn (fun z => ENNReal.ofReal (g i z)) (Icc (lo i) (hi i)) :=
      ENNReal.continuous_ofReal.comp_continuousOn (gc i)
    classical
    rw [← piecewise_eq_indicator]
    exact this.measurable_piecewise continuousOn_const measurableSet_Icc
  have mG : Measurable G := Finset.measurable_sum _ fun i _ => mg i
  have int0 : ∀ i, 0 ≤ ∫ z in (lo i)..(hi i), g i z := fun i =>
    intervalIntegral.integral_nonneg (l1 i) (g0 i)
  have step : ENNReal.ofReal Real.pi * dir (Loss a b c Φ Θ) ≤
      ENNReal.ofReal (∑ i, ∫ z in (lo i)..(hi i), g i z) := by
    rw [turn_average h Φ Θ]
    calc _ ≤ ∫⁻ p, G (ht a p) ∂dir := by
          refine lintegral_mono_ae ?_
          have hne : ∀ᵐ p ∂dir, p ≠ 0 := by
            refine TakeOver.dir_ac.ae_le ?_
            exact Measure.ae_ne volume 0
          filter_upwards [hne] with p hp
          by_cases he : ∃ τ, (p, τ) ∈ Pairs a b c Φ Θ
          · obtain ⟨τ, hτ⟩ := he
            obtain ⟨h1, h2, h3⟩ := fibre h Φ Θ hp hτ
            refine (fibre_vol h Φ Θ hp h1 h2 h3).trans ?_
            obtain ⟨i, hi', hg⟩ := H _ h3 h1 h2
            refine (ENNReal.ofReal_le_ofReal hg).trans ?_
            have := Finset.single_le_sum (f := fun i => (Icc (lo i) (hi i)).indicator
              (fun z => ENNReal.ofReal (g i z)) (ht a p)) (fun _ _ => bot_le) (Finset.mem_univ i)
            simpa only [indicator_of_mem hi'] using this
          · have : {τ | (p, τ) ∈ Pairs a b c Φ Θ} = ∅ := by
              ext τ; simpa using fun hh => he ⟨τ, hh⟩
            rw [this]; simp
      _ = ∫⁻ z in Icc 0 1, G z := by rw [← map_ht h.na, lintegral_map mG (measurable_ht a)]
      _ ≤ ∫⁻ z, G z := setLIntegral_le_lintegral _ _
      _ = ∑ i, ENNReal.ofReal (∫ z in (lo i)..(hi i), g i z) := by
          rw [lintegral_finsetSum _ fun i _ => mg i]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (l1 i),
            ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal
            ((gc i).integrableOn_Icc) ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall (g0 i)))]
      _ = _ := (ENNReal.ofReal_sum_of_nonneg fun i _ => int0 i).symm
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top step
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => int0 i)] at this

end SharedWinner
