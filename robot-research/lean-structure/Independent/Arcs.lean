import Independent.ArcTools

/-!
# Arcs on the circle (note 007, "Arcs", "Uniform estimates")

The directions of the planar vectors are points of the circle `Real.Angle`; the arc of a ray is the CLOSED arc
of half-width `halfWidth` (the text has open arcs).
-/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules Exchange Cutting Interval
open StarBases (norm_sq_frame un norm_un inner_un)

namespace Independent

/-! ### 1. The circle -/

lemma cos_norm (a : Real.Angle) : Real.Angle.cos a = Real.cos ‖a‖ := by
  induction a using Real.Angle.induction_on with
  | _ y =>
    change _ = Real.cos ‖((y : ℝ) : AddCircle (2 * Real.pi))‖
    rw [AddCircle.norm_eq, Real.cos_abs, Real.cos_sub_int_mul_two_pi, Real.Angle.cos_coe]

lemma norm_le_pi (a : Real.Angle) : ‖a‖ ≤ Real.pi := by
  have := AddCircle.norm_le_half_period (2 * Real.pi) (x := a) (by positivity)
  rwa [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero] at this

/-- Directions in the plane orthogonal to `n`. -/
lemma exists_ang {n : E} (hn : n ≠ 0) : ∃ ang : E → Real.Angle, ∀ r s : E, ⟪r, n⟫_ℝ = 0 → ⟪s, n⟫_ℝ = 0 →
    ⟪r, s⟫_ℝ = ‖r‖ * ‖s‖ * Real.cos ‖ang r - ang s‖ := by
  obtain ⟨b, hb⟩ := TenBases.exists_basis (un n) (norm_un hn)
  let z : E → ℂ := fun r => ⟨⟪r, b 1⟫_ℝ, ⟪r, b 2⟫_ℝ⟩
  have f := fun u w => norm_sq_frame (b.orthonormal.1 0) (b.orthonormal.1 1) (b.orthonormal.1 2)
    (b.orthonormal.2 (by decide)) (b.orthonormal.2 (by decide)) (b.orthonormal.2 (by decide)) u w
  have o : ∀ r, ⟪r, n⟫_ℝ = 0 → ⟪r, b 0⟫_ℝ = 0 := fun r h => by rw [hb]; simp [un, inner_smul_right, h]
  have nz : ∀ r, ⟪r, n⟫_ℝ = 0 → ‖z r‖ = ‖r‖ := by
    intro r h
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq r, f r r, o r h, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  refine ⟨fun r => (Complex.arg (z r) : Real.Angle), fun r s hr hs => ?_⟩
  rw [← cos_norm, ← Real.Angle.coe_sub, Real.Angle.cos_coe, Real.cos_sub, f r s, o r hr, ← nz r hr, ← nz s hs]
  have r1 := Complex.norm_mul_cos_arg (z r)
  have r2 := Complex.norm_mul_sin_arg (z r)
  have s1 := Complex.norm_mul_cos_arg (z s)
  have s2 := Complex.norm_mul_sin_arg (z s)
  have e1 : (z r).re = ⟪r, b 1⟫_ℝ := rfl
  have e2 : (z r).im = ⟪r, b 2⟫_ℝ := rfl
  have e3 : (z s).re = ⟪s, b 1⟫_ℝ := rfl
  have e4 : (z s).im = ⟪s, b 2⟫_ℝ := rfl
  rw [← e1, ← e2, ← e3, ← e4]
  linear_combination -(z s).re * r1 - ‖z r‖ * Real.cos (z r).arg * s1 - (z s).im * r2 -
    ‖z r‖ * Real.sin (z r).arg * s2

/-! ### 2. Squared cosines and planar lengths -/

lemma planar_orth {n a : E} (hn : n ≠ 0) (ha : ⟪a, n⟫_ℝ ≠ 0) : ⟪planar n a, n⟫_ℝ = 0 := by
  have := norm_ne_zero_iff.2 hn
  simp only [planar, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
  field_simp; ring

/-- A ray that is neither orthogonal nor parallel to `n`: `0 < c < 1` and `|r|² = (1-c)/c`. -/
lemma csq_facts {n a : E} (hn : n ≠ 0) (ha0 : a ≠ 0) (ha : ⟪a, n⟫_ℝ ≠ 0) (hp : ∀ r : ℝ, a ≠ r • n) :
    0 < csq a n ∧ csq a n < 1 ∧ 0 < ‖planar n a‖ ∧ ‖planar n a‖ ^ 2 = (1 - csq a n) / csq a n := by
  have N := norm_pos_iff.2 hn
  have A := norm_pos_iff.2 ha0
  have c0 : 0 < csq a n := by unfold csq; positivity
  have p0 : 0 < ‖planar n a‖ := by
    rw [norm_pos_iff]
    intro h
    unfold planar at h
    rw [sub_eq_zero] at h
    refine hp (⟪a, n⟫_ℝ / ‖n‖ * ‖n‖⁻¹) ?_
    rw [mul_smul, ← h, smul_smul, show ⟪a, n⟫_ℝ / ‖n‖ * (‖n‖ / ⟪a, n⟫_ℝ) = 1 by field_simp, one_smul]
  have e : ‖planar n a‖ ^ 2 = (1 - csq a n) / csq a n := by
    rw [norm_planar_sq hn ha, sub_div, div_self c0.ne']
    unfold csq; field_simp
  refine ⟨c0, ?_, p0, e⟩
  have : 0 < (1 - csq a n) / csq a n := by rw [← e]; positivity
  have := (div_pos_iff_of_pos_right c0).1 this
  linarith

lemma halfWidth_eq {n a : E} (hn : n ≠ 0) (ha0 : a ≠ 0) (ha : ⟪a, n⟫_ℝ ≠ 0) (hp : ∀ r : ℝ, a ≠ r • n) :
    halfWidth (csq a n) = 1.18577 - 47 / 40 * Real.log ‖planar n a‖ := by
  obtain ⟨c0, c1, p0, e⟩ := csq_facts hn ha0 ha hp
  have : Real.log (csq a n / (1 - csq a n)) = - (2 * Real.log ‖planar n a‖) := by
    rw [← inv_div, Real.log_inv, ← e, Real.log_pow]; push_cast; ring
  unfold halfWidth; rw [this]; ring

/-- A common point of two arcs: compatible. -/
lemma compatible_of_mem {n a b : E} (hn : n ≠ 0) {ang : E → Real.Angle}
    (hang : ∀ r s : E, ⟪r, n⟫_ℝ = 0 → ⟪s, n⟫_ℝ = 0 → ⟪r, s⟫_ℝ = ‖r‖ * ‖s‖ * Real.cos ‖ang r - ang s‖)
    (a0 : a ≠ 0) (ha : ⟪a, n⟫_ℝ ≠ 0) (pa : ∀ r : ℝ, a ≠ r • n) (b0 : b ≠ 0) (hb : ⟪b, n⟫_ℝ ≠ 0)
    (pb : ∀ r : ℝ, b ≠ r • n) {z : Real.Angle}
    (za : z ∈ Metric.closedBall (ang (planar n a)) (halfWidth (csq a n)))
    (zb : z ∈ Metric.closedBall (ang (planar n b)) (halfWidth (csq b n))) : Compatible n a b := by
  have A := csq_facts hn a0 ha pa
  have B := csq_facts hn b0 hb pb
  rw [Metric.mem_closedBall, halfWidth_eq hn a0 ha pa] at za
  rw [Metric.mem_closedBall, halfWidth_eq hn b0 hb pb] at zb
  have t : ‖ang (planar n a) - ang (planar n b)‖ ≤ dist z (ang (planar n a)) + dist z (ang (planar n b)) := by
    rw [← dist_eq_norm]; exact dist_triangle_left _ _ _
  have := arcs_meet A.2.2.1 B.2.2.1 (norm_nonneg _) (norm_le_pi _) (t.trans (add_le_add za zb))
  unfold Compatible
  rw [hang _ _ (planar_orth hn ha) (planar_orth hn hb)]
  linarith

/-- `RS < 1`: compatible. -/
lemma compatible_of_lt {n a b : E} (h : ‖planar n a‖ * ‖planar n b‖ < 1) : Compatible n a b := by
  have := neg_le_of_abs_le (abs_real_inner_le_norm (planar n a) (planar n b))
  unfold Compatible; linarith

/-! ### 3. Numbers -/

lemma log_lower {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, y ^ (2 * i + 1) / (2 * i + 1) ≤ Real.log ((1 + y) / (1 - y)) := by
  linarith [Real.sum_range_le_log_div h0 h1 n]

/-- `B` increases. -/
lemma halfWidth_mono {c d : ℝ} (h0 : 0 < c) (h : c ≤ d) (h1 : d < 1) : halfWidth c ≤ halfWidth d := by
  unfold halfWidth
  have p : 0 < c / (1 - c) := div_pos h0 (by linarith)
  have : c / (1 - c) ≤ d / (1 - d) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have := Real.log_le_log p this
  linarith

/-- No arc for `c ≤ 0.117`. -/
lemma halfWidth_neg : halfWidth 0.117 < 0 := by
  have h := log_lower (y := 383 / 500) (by norm_num) (by norm_num) 12
  have e : Real.log (0.117 / (1 - 0.117)) = - Real.log ((1 + 383 / 500) / (1 - 383 / 500)) := by
    rw [← Real.log_inv]; norm_num
  have : (2.019:ℝ) ≤ 2 * ∑ i ∈ Finset.range 12, ((383:ℝ) / 500) ^ (2 * i + 1) / (2 * i + 1) := by
    norm_num [Finset.sum_range_succ]
  unfold halfWidth; rw [e]; linarith

lemma lt_of_halfWidth {c : ℝ} (h0 : 0 < c) (h : 0 ≤ halfWidth c) : 0.117 < c := by
  by_contra hc
  have := halfWidth_mono h0 (not_lt.1 hc) (by norm_num)
  linarith [halfWidth_neg]

/-! ### 4. The test -/

lemma clipped_nonneg (c : ℝ) : 0 ≤ clipped c := le_max_left _ _

lemma volume_arc [Fact (0 < 2 * Real.pi)] (z : AddCircle (2 * Real.pi)) (c : ℝ) :
    (volume : Measure (AddCircle (2 * Real.pi))).real (Metric.closedBall z (halfWidth c)) = 2 * clipped c := by
  have h := AddCircle.volume_closedBall (T := 2 * Real.pi) (x := z) (halfWidth c)
  have p := Real.pi_pos
  unfold Measure.real
  refine (congrArg ENNReal.toReal h).trans ?_
  rw [ENNReal.toReal_ofReal', clipped]
  rcases le_total Real.pi (halfWidth c) with h1 | h1
  · rw [min_eq_left (by linarith), min_eq_left h1, max_eq_left (by positivity), max_eq_right p.le]
  · rw [min_eq_right (by linarith), min_eq_right h1]
    rcases le_total 0 (halfWidth c) with h2 | h2
    · rw [max_eq_left (by linarith), max_eq_right h2]
    · rw [max_eq_right (by linarith), max_eq_left h2]; ring

section
variable {V : Type} {x : V → E} {F : Set (Finset V)} {v : V}

lemma not_smul (hF : Family x F v) {t : Finset V} (hU : Untouched x v t) (h3 : IsBase x t) {a : V} (ha : a ∈ t) :
    ∀ r : ℝ, x a ≠ r • x v := by
  intro r hr
  obtain ⟨c3, o⟩ := isBase_iff.1 h3
  obtain ⟨b, hb, hab⟩ := Finset.exists_mem_ne (by omega : 1 < t.card) a
  have h := o a ha b hb hab.symm
  rw [hr, inner_smul_left, conj_trivial] at h
  rcases mul_eq_zero.1 h with h | h
  · rw [h, zero_smul] at hr; exact hF.rays.ne_zero a hr
  · exact hU b hb (by rw [real_inner_comm]; exact h)

/-- **The test with arcs** (math-model 007, "Arcs"). -/
theorem arcTest : ArcTest := by
  classical
  intro V x F v hF R hR hcov hsum
  have := Fact.mk Real.two_pi_pos
  have n0 := hF.rays.ne_zero v
  have nz := hF.rays.ne_zero
  obtain ⟨ang, hang⟩ := exists_ang n0
  let A : V → Set (AddCircle (2 * Real.pi)) :=
    fun a => Metric.closedBall (ang (planar (x v) (x a))) (halfWidth (csq (x a) (x v)))
  have mA : ∀ a, MeasurableSet (A a) := fun a => Metric.isClosed_closedBall.measurableSet
  have vA : ∀ a, (volume : Measure (AddCircle (2 * Real.pi))).real (A a) = 2 * clipped (csq (x a) (x v)) :=
    fun a => volume_arc _ _
  -- a common point
  obtain ⟨z, hz⟩ : ∃ z, ∀ t ∈ R, ∃ a ∈ t, z ∈ A a := by
    by_contra hcon
    push Not at hcon
    have hc : (Set.univ : Set (AddCircle (2 * Real.pi))) ⊆ ⋃ t ∈ R, (⋃ a ∈ t, A a)ᶜ := by
      intro z _
      obtain ⟨t, ht, h⟩ := hcon z
      simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists]
      exact ⟨t, ht, h⟩
    have h1 := (measureReal_mono (μ := volume) hc (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le R _)
    have hu : (volume : Measure (AddCircle (2 * Real.pi))).real Set.univ = 2 * Real.pi := by
      unfold Measure.real
      rw [AddCircle.measure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le]
    have h2 : ∀ t ∈ R, (volume : Measure (AddCircle (2 * Real.pi))).real (⋃ a ∈ t, A a)ᶜ =
        2 * (Real.pi - W x v t) := by
      intro t ht
      obtain ⟨hb, hU⟩ := hR t ht
      rw [measureReal_compl (Finset.measurableSet_biUnion t fun a _ => mA a), hu,
        measureReal_biUnion_finset ?_ fun a _ => mA a]
      · rw [Finset.sum_congr rfl fun a _ => vA a, ← Finset.mul_sum, W]; ring
      · intro a ha b hb' hab
        refine Set.disjoint_left.2 fun z h1 h2 => ?_
        have cp := compatible_of_mem n0 hang (nz a) (hU a ha) (not_smul hF hU hb ha) (nz b) (hU b hb')
          (not_smul hF hU hb hb') h1 h2
        exact cp.not_orth n0 (hU a ha) (hU b hb') ((isBase_iff.1 hb).2 a ha b hb' hab)
    rw [hu, Finset.sum_congr rfl h2, ← Finset.mul_sum] at h1
    linarith
  -- the selected rays
  have sel : ∀ t, ∃ a, t ∈ F → Untouched x v t → a ∈ t ∧ (z ∈ A a ∨ 0.883 ≤ csq (x a) (x v)) := by
    intro t
    by_cases h : t ∈ F ∧ Untouched x v t
    · rcases hcov t h.1 h.2 with h1 | ⟨a, ha, h1⟩
      · obtain ⟨a, ha, h2⟩ := hz t h1; exact ⟨a, fun _ _ => ⟨ha, Or.inl h2⟩⟩
      · exact ⟨a, fun _ _ => ⟨ha, Or.inr h1⟩⟩
    · exact ⟨v, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose r hr using sel
  refine selection x F v hF r (fun t h hU => (hr t h hU).1) fun t ht s hs hU hU' => ?_
  obtain ⟨m1, k1⟩ := hr t ht hU
  obtain ⟨m2, k2⟩ := hr s hs hU'
  have q1 := not_smul hF hU (hF.misses t ht).1 m1
  have q2 := not_smul hF hU' (hF.misses s hs).1 m2
  obtain ⟨c0, c1, p0, e⟩ := csq_facts n0 (nz _) (hU _ m1) q1
  obtain ⟨d0, d1, p0', e'⟩ := csq_facts n0 (nz _) (hU' _ m2) q2
  -- a high ray and a ray with `c > 0.117`
  have high : ∀ {c d P Q : ℝ}, 0 < c → 0 < d → 0 < P → 0 < Q → P ^ 2 = (1 - c) / c → Q ^ 2 = (1 - d) / d →
      0.883 ≤ c → 0.117 < d → P * Q < 1 := by
    intro c d P Q hc hd hP hQ e1 e2 h1 h2
    have : (P * Q) ^ 2 < 1 := by
      rw [mul_pow, e1, e2, div_mul_div_comm, div_lt_one (by positivity)]; nlinarith
    exact (sq_lt_one_iff₀ (by positivity)).1 this
  have low : ∀ {a : V}, 0 < csq (x a) (x v) → z ∈ A a → 0.117 < csq (x a) (x v) := by
    intro a h0 h
    refine lt_of_halfWidth h0 ?_
    exact dist_nonneg.trans (Metric.mem_closedBall.1 h)
  rcases k1 with k1 | k1
  · rcases k2 with k2 | k2
    · exact compatible_of_mem n0 hang (nz _) (hU _ m1) q1 (nz _) (hU' _ m2) q2 k1 k2
    · refine compatible_of_lt ?_
      rw [mul_comm]; exact high d0 c0 p0' p0 e' e k2 (low c0 k1)
  · refine compatible_of_lt (high c0 d0 p0 p0' e e' k1 ?_)
    rcases k2 with k2 | k2
    · exact low d0 k2
    · linarith

end

end Independent
