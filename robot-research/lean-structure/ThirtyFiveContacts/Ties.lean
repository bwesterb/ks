import ThirtyFiveContacts.Reduce

/-! # Ties and poles have measure zero; the frame law is invariant -/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open Classical TriangleRules

namespace ThirtyFiveContacts
open Polygon (Frame)
open PatternRule (dir)

instance : IsProbabilityMeasure frames := by unfold frames; infer_instance

/-- **The law of the random frame does not change under any linear isometry.** -/
theorem frames_invariant (L : E ≃ₗᵢ[ℝ] E) : MeasurePreserving (Prod.map L L) frames frames :=
  (PatternRule.dir_preserving L).prod (PatternRule.dir_preserving L)

lemma sin_level (m κ : ℝ) : {θ : ℝ | Real.sin (m - 6 * θ) = κ}.Countable := by
  by_cases h : ∃ θ₀, Real.sin (m - 6 * θ₀) = κ
  · obtain ⟨θ₀, h0⟩ := h
    refine ((countable_range fun k : ℤ => (m - (m - 6 * θ₀ - 2 * k * Real.pi)) / 6).union
      (countable_range fun k : ℤ => (m - ((2 * k + 1) * Real.pi - (m - 6 * θ₀))) / 6)).mono fun θ hθ => ?_
    obtain ⟨k, e | e⟩ := Real.sin_eq_sin_iff.1 ((show Real.sin (m - 6 * θ) = κ from hθ).trans h0.symm)
    · left; exact ⟨k, by show _ / 6 = θ; rw [e]; ring⟩
    · right; exact ⟨k, by show _ / 6 = θ; rw [e]; ring⟩
  · convert countable_empty (α := ℝ); ext θ; exact ⟨fun k => h ⟨θ, k⟩, fun k => k.elim⟩

lemma cos_level {A B δ η : ℝ} (h : A ≠ B) : {θ : ℝ | A + ε * Real.cos (6 * (δ - θ)) = B + ε * Real.cos (6 * (η - θ))}.Countable := by
  set c := Real.sin (3 * (δ - η)) with hc
  refine (sin_level (3 * (δ + η)) ((A - B) / (2 * ε * c))).mono fun θ hθ => ?_
  have hθ : A + ε * Real.cos (6 * (δ - θ)) = B + ε * Real.cos (6 * (η - θ)) := hθ
  have e := Real.cos_sub_cos (6 * (δ - θ)) (6 * (η - θ))
  rw [show (6 * (δ - θ) + 6 * (η - θ)) / 2 = 3 * (δ + η) - 6 * θ by ring, show (6 * (δ - θ) - 6 * (η - θ)) / 2 = 3 * (δ - η) by ring, ← hc] at e
  have k : A - B = Real.sin (3 * (δ + η) - 6 * θ) * (2 * ε * c) := by linear_combination hθ - ε * e
  have c0 : 2 * ε * c ≠ 0 := fun q => h (by rw [q, mul_zero] at k; linarith)
  exact (eq_div_iff c0).2 k.symm

lemma perp_inner (p u : E) : ⟪p, perp p u⟫_ℝ = 0 := by
  unfold perp; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases h : ‖p‖ = 0
  · rw [norm_eq_zero.1 h]; simp
  · field_simp; ring

lemma perp_eq_zero {p u : E} (h : perp p u = 0) : u = (⟪p, u⟫_ℝ / ‖p‖ ^ 2) • p := sub_eq_zero.1 h

/-- A unit vector `p` and a vector off its line: axes for `p`. -/
lemma exists_axes {p u : E} (np : ‖p‖ = 1) (hu : perp p u ≠ 0) : ∃ b c, Frame p b c := by
  have h0 : ‖perp p u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  obtain ⟨c, hc⟩ := exists_axis (x := p) (y := ‖perp p u‖⁻¹ • perp p u) np
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]) (by rw [inner_smul_right, perp_inner, mul_zero])
  exact ⟨_, c, hc⟩

/-- The azimuth of a vector off the line of the pole. -/
lemma azimuth {p b c u : E} (F : Frame p b c) (hu : perp p u ≠ 0) :
    ∃ R δ, 0 < R ∧ ⟪u, b⟫_ℝ = R * Real.cos δ ∧ ⟪u, c⟫_ℝ = R * Real.sin δ := by
  have k : ⟪u, b⟫_ℝ = 0 → ⟪u, c⟫_ℝ = 0 → False := fun h1 h2 => hu (by
    have := frame_expand F u
    rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero, real_inner_comm] at this
    unfold perp; rw [F.na, one_pow, div_one]; exact sub_eq_zero.2 this)
  generalize ⟪u, b⟫_ℝ = X at *
  generalize ⟪u, c⟫_ℝ = Y at *
  exact ⟨‖(⟨X, Y⟩ : ℂ)‖, Complex.arg ⟨X, Y⟩, norm_pos_iff.2 fun h0 => k (congrArg Complex.re h0) (congrArg Complex.im h0),
    (Complex.norm_mul_cos_arg ⟨X, Y⟩).symm, (Complex.norm_mul_sin_arg ⟨X, Y⟩).symm⟩

lemma tie_volume {A B : ℝ} (h : A ≠ B) (δ η : ℝ) :
    volume {θ : ℝ | θ ∈ Ioo (-Real.pi) Real.pi ∧ A + ε * Real.cos (6 * (δ - θ)) = B + ε * Real.cos (6 * (η - θ))} = 0 :=
  measure_mono_null (fun _ q => q.2) ((cos_level h).measure_zero volume)

lemma measurable_ties (u w : E) : MeasurableSet {f : E × E | score f.1 f.2 u = score f.1 f.2 w} :=
  measurableSet_eq_fun (measurable_score u) (measurable_score w)

lemma measurable_tie (p u w : E) : MeasurableSet {q | score p q u = score p q w} :=
  measurable_prodMk_left (x := p) (measurable_ties u w)

/-- At a pole at which two rays have different heights (and that is on neither), the scores differ for almost all spins. -/
lemma tie_spin {p u w : E} (np : ‖p‖ = 1) (nu : ‖u‖ = 1) (nw : ‖w‖ = 1) (hu : perp p u ≠ 0) (hw : perp p w ≠ 0)
    (h : |⟪p, u⟫_ℝ| ≠ |⟪p, w⟫_ℝ|) : dir {q | score p q u = score p q w} = 0 := by
  have ⟨b, c, F⟩ := exists_axes np hu
  have ⟨R, δ, hR, e1, e2⟩ := azimuth F hu
  have ⟨R', δ', hR', e1', e2'⟩ := azimuth F hw
  have k1 : ∀ (r : ℝ) (q : E), r ≠ 0 → (r • q ∈ {q | score p q u = score p q w} ↔ q ∈ {q | score p q u = score p q w}) := by
    intro r q hr; simp only [mem_setOf_eq, score_smul_ref hr]
  have k2 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ θ, pnt p b c t θ ∈ {q | score p q u = score p q w} ↔
      |⟪p, u⟫_ℝ| + ε * Real.cos (6 * (δ - θ)) = |⟪p, w⟫_ℝ| + ε * Real.cos (6 * (δ' - θ)) := by
    intro t ht θ
    have q := pnt_inner F t θ
    rw [mem_setOf_eq, score_planar F nu hR (root ht).1 e1 e2 q.2.1 q.2.2, score_planar F nw hR' (root ht).1 e1' e2' q.2.1 q.2.2]
  refine (spin_dir F (measurable_tie p u w) k1 k2).trans ?_
  rw [tie_volume h, mul_zero]

/-- **Ties have measure zero**, for any two different rays. -/
theorem ties_null {u w : E} (hu : u ≠ 0) (hw : w ≠ 0) (par : ∀ r : ℝ, w ≠ r • u) :
    ∀ᵐ f ∂frames, score f.1 f.2 u ≠ score f.1 f.2 w := by
  have nu := norm_ne_zero_iff.2 hu
  have nw := norm_ne_zero_iff.2 hw
  -- unit vectors
  set u' := ‖u‖⁻¹ • u with hu'
  set w' := ‖w‖⁻¹ • w with hw'
  have nu' : ‖u'‖ = 1 := by rw [hu', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nu]
  have nw' : ‖w'‖ = 1 := by rw [hw', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nw]
  have par' : ∀ r : ℝ, w' ≠ r • u' := fun r h => par (‖w‖ * (r * ‖u‖⁻¹)) (by
    have : w = ‖w‖ • w' := by rw [hw', smul_smul, mul_inv_cancel₀ nw, one_smul]
    refine this.trans ?_
    rw [h, hu', smul_smul, smul_smul]; congr 1; ring)
  have par'' : ∀ r : ℝ, u' ≠ r • w' := fun r h => by
    have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at h; rw [h] at nu'; simp at nu'
    exact par' r⁻¹ (by rw [h, smul_smul, inv_mul_cancel₀ r0, one_smul])
  have e : ∀ f : E × E, score f.1 f.2 u = score f.1 f.2 w ↔ score f.1 f.2 u' = score f.1 f.2 w' := fun f => by
    rw [hu', hw', score_smul (inv_ne_zero nu), score_smul (inv_ne_zero nw)]
  have mS : MeasurableSet {f : E × E | score f.1 f.2 u' = score f.1 f.2 w'} := measurable_ties u' w'
  rw [ae_iff]
  simp only [ne_eq, not_not, e]
  unfold frames
  rw [Measure.measure_prod_null mS]
  have ae : ∀ {a : E}, a ≠ 0 → ∀ᵐ p ∂dir, ⟪p, a⟫_ℝ ≠ 0 := fun ha => by rw [ae_iff]; simpa using plane_null ha
  have h1 : u' - w' ≠ 0 := fun h => par' 1 (by rw [one_smul]; exact (sub_eq_zero.1 h).symm)
  have h2 : u' + w' ≠ 0 := fun h => par' (-1) (by rw [neg_one_smul]; exact (neg_eq_of_add_eq_zero_right h).symm)
  have h3 : perp u' w' ≠ 0 := fun h => par' _ (perp_eq_zero h)
  have h4 : perp w' u' ≠ 0 := fun h => par'' _ (perp_eq_zero h)
  filter_upwards [ae h1, ae h2, ae h3, ae h4] with p p1 p2 p3 p4
  have p0 : p ≠ 0 := by rintro rfl; simp at p1
  have np := norm_ne_zero_iff.2 p0
  have off : ∀ {a b : E}, ‖a‖ = 1 → ⟪p, perp a b⟫_ℝ ≠ 0 → perp (‖p‖⁻¹ • p) a ≠ 0 := by
    intro a b na h h0
    rw [perp_smul_pole (inv_ne_zero np)] at h0
    have k := perp_eq_zero h0
    have r0 : ⟪p, a⟫_ℝ / ‖p‖ ^ 2 ≠ 0 := fun q => by rw [q, zero_smul] at k; rw [k] at na; simp at na
    have := perp_inner a b
    rw [k, real_inner_smul_left, ← k] at this
    exact h ((mul_eq_zero.1 this).resolve_left r0)
  have := tie_spin (p := ‖p‖⁻¹ • p) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ np]) nu' nw' (off nu' p3) (off nw' p4) (by
    rw [real_inner_smul_left, real_inner_smul_left]
    intro h
    rcases abs_eq_abs.1 h with h | h
    · refine p1 ?_; rw [inner_sub_right, mul_left_cancel₀ (inv_ne_zero np) h, sub_self]
    · refine p2 ?_; rw [← mul_neg] at h; rw [inner_add_right, mul_left_cancel₀ (inv_ne_zero np) h, neg_add_cancel])
  simp only [score_smul_pole (inv_ne_zero np)] at this
  exact this

end ThirtyFiveContacts
