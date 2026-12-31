import TwentyFiveExtra.MarkArc

/-!
# A lower bound for the probability that a marked path goes on (056t, section 3)

`z = ax 1` is marked, `x = ax 0` a candidate, `y = cos β • z + sin β • ax 2`.  `Up σ β s`: this mark, and `y` (`σ = -1`: also its mirror image in the plane of `x` and `ax 2`;
`σ = 1`: one of the two) is a candidate.  `two_up`: twice the probability of "mark and `y`" is at least the sum of the two.  `cell_ge`: a rectangle of heights and azimuths in the event.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace ExcludedRows

open TriangleRules (E)
open TwoAverages Polygon Mates SharedWinner WeightedWinners BlockedCandidates StarBases TwentyFiveExtra
open PatternRule (dir)

def Up (σ β s : ℝ) : Set E := {p | p ∈ Mark s ∧ ‖p‖ < √3 * (cos β * |⟪p, ax 1⟫_ℝ| + σ * (sin β * |⟪p, ax 2⟫_ℝ|))}

lemma m_up (σ β s : ℝ) : MeasurableSet (Up σ β s) := by
  have : MeasurableSet {p : E | ‖p‖ < √3 * (cos β * |⟪p, ax 1⟫_ℝ| + σ * (sin β * |⟪p, ax 2⟫_ℝ|))} := measurableSet_lt (by fun_prop) (by fun_prop)
  exact (m_mark s).inter this

theorem two_up {β s : ℝ} (c0 : 0 ≤ cos β) (s0 : 0 ≤ sin β) :
    dir.real (Up 1 β s) + dir.real (Up (-1) β s) ≤ 2 * dir.real (Mark s ∩ {p | Cand p (at' (ax 1) (ax 2) β)}) := by
  set M := Mark s
  set Y : Set E := {p | Cand p (at' (ax 1) (ax 2) β)}
  have mY : MeasurableSet Y := m_cand _
  have mM : MeasurableSet M := m_mark s
  have m2 : MeasurableSet (refl (ax 1) ⁻¹' (M ∩ Y)) := (refl (ax 1)).continuous.measurable (mM.inter mY)
  have e : dir.real (refl (ax 1) ⁻¹' (M ∩ Y)) = dir.real (M ∩ Y) := by
    unfold Measure.real
    rw [(PatternRule.dir_preserving (refl (ax 1))).measure_preimage (mM.inter mY).nullMeasurableSet]
  have h3 : ∀ p : E, ⟪refl (ax 1) p, ax 2⟫_ℝ = ⟪p, ax 2⟫_ℝ := fun p => by have := refl_side p (π / 2); rwa [ax_at1] at this
  have y1 : ∀ p : E, p ∈ Y ↔ ‖p‖ ^ 2 < 3 * (cos β * ⟪p, ax 1⟫_ℝ + sin β * ⟪p, ax 2⟫_ℝ) ^ 2 := fun p => by
    simp only [Y, mem_ofPred_eq, Cand, inner_at]
  have y2 : ∀ p : E, refl (ax 1) p ∈ Y ↔ ‖p‖ ^ 2 < 3 * (cos β * -⟪p, ax 1⟫_ℝ + sin β * ⟪p, ax 2⟫_ℝ) ^ 2 := fun p => by
    simp only [Y, mem_ofPred_eq, Cand, inner_at, refl_pole, h3, LinearIsometryEquiv.norm_map]
  have sq3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have sub1 : Up 1 β s ⊆ (M ∩ Y) ∪ refl (ax 1) ⁻¹' (M ∩ Y) := by
    rintro p ⟨hp, h⟩
    have h' := pow_lt_pow_left₀ h (norm_nonneg p) two_ne_zero
    rw [mul_pow, sq3] at h'
    by_cases k : p ∈ Y
    · exact Or.inl ⟨hp, k⟩
    · refine Or.inr ⟨(refl_mark s p).2 hp, (y2 p).2 ?_⟩
      rw [y1] at k
      rcases abs_cases ⟪p, ax 1⟫_ℝ with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases ⟪p, ax 2⟫_ℝ with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] at h' <;> nlinarith
  have sub2 : Up (-1) β s ⊆ (M ∩ Y) ∩ refl (ax 1) ⁻¹' (M ∩ Y) := by
    rintro p ⟨hp, h⟩
    have a0 := abs_nonneg ⟪p, ax 1⟫_ℝ
    have b0 := abs_nonneg ⟪p, ax 2⟫_ℝ
    have q0 := mul_nonneg s0 b0
    have q1 := mul_nonneg c0 a0
    have h' := pow_lt_pow_left₀ h (norm_nonneg p) two_ne_zero
    rw [mul_pow, sq3] at h'
    have k0 : 0 ≤ cos β * |⟪p, ax 1⟫_ℝ| * (sin β * |⟪p, ax 2⟫_ℝ|) := mul_nonneg q1 q0
    have k1 : ‖p‖ ^ 2 < 3 * (cos β * |⟪p, ax 1⟫_ℝ| + sin β * |⟪p, ax 2⟫_ℝ|) ^ 2 := by nlinarith
    refine ⟨⟨hp, (y1 p).2 ?_⟩, ⟨(refl_mark s p).2 hp, (y2 p).2 ?_⟩⟩ <;>
    rcases abs_cases ⟪p, ax 1⟫_ℝ with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases ⟪p, ax 2⟫_ℝ with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] at h' k1 <;> nlinarith
  have u := measureReal_union_add_inter (μ := dir) (s := M ∩ Y) m2
  have a := measureReal_mono (μ := dir) sub1
  have b := measureReal_mono (μ := dir) sub2
  linarith

/-- The condition on height and azimuth, counted from `-ax 2`. -/
def QU (σ β s z u : ℝ) : Prop :=
  1 < 3 * z ^ 2 ∧ 1 < 3 * ((1 - z ^ 2) * sin u ^ 2) ∧ 3 * ((1 - z ^ 2) * cos (s + π / 2 - u) ^ 2) ≤ 1 ∧ 3 * ((1 - z ^ 2) * sin (s + π / 2 - u) ^ 2) ≤ 1 ∧
    1 < √3 * (cos β * z + σ * (sin β * √((1 - z ^ 2) * cos u ^ 2)))

lemma char_up {σ β s : ℝ} {p : E} (hp : p ≠ 0) {α : ℝ} (hα : Az (ax 1) (-ax 2) (ax 0) p α) : p ∈ Up σ β s ↔ QU σ β s (ht (ax 1) p) α := by
  have n := norm_pos_iff.2 hp
  have n2 : (0:ℝ) < ‖p‖ ^ 2 := by positivity
  set z := ht (ax 1) p with hz
  have hc : ∀ X : ℝ, ‖p‖ ^ 2 < 3 * (‖p‖ ^ 2 * X) ↔ 1 < 3 * X := fun X => by
    rw [show 3 * (‖p‖ ^ 2 * X) = ‖p‖ ^ 2 * (3 * X) by ring, lt_mul_iff_one_lt_right n2]
  have hc' : ∀ X : ℝ, 3 * (‖p‖ ^ 2 * X) ≤ ‖p‖ ^ 2 ↔ 3 * X ≤ 1 := fun X => by
    rw [show 3 * (‖p‖ ^ 2 * X) = ‖p‖ ^ 2 * (3 * X) by ring, mul_le_iff_le_one_right n2]
  have p1 : ⟪p, ax 1⟫_ℝ ^ 2 = ‖p‖ ^ 2 * z ^ 2 := ht_sq hp
  have p0 : ⟪p, ax 0⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ((1 - z ^ 2) * sin α ^ 2) := by
    have := hα (π / 2); rw [cos_pi_div_two_sub] at this
    simpa [at'] using this
  have p2 : ⟪p, ax 2⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ((1 - z ^ 2) * cos α ^ 2) := by
    have := hα 0; rw [zero_sub, cos_neg] at this
    simpa [at'] using this
  have a1 : |⟪p, ax 1⟫_ℝ| = ‖p‖ * z := by rw [hz, ht]; field_simp
  have a2 : |⟪p, ax 2⟫_ℝ| = ‖p‖ * √((1 - z ^ 2) * cos α ^ 2) := by
    rw [← sqrt_sq_eq_abs, p2, sqrt_mul n2.le, sqrt_sq n.le]
  have q1 := hα (s + π / 2)
  have q2 := hα (s + π / 2 + π / 2)
  rw [show s + π / 2 + π / 2 - α = (s + π / 2 - α) + π / 2 by ring, cos_add_pi_div_two, neg_sq] at q2
  rw [← at_shift, ← hz] at q1 q2
  have l : ‖p‖ < √3 * (cos β * (‖p‖ * z) + σ * (sin β * (‖p‖ * √((1 - z ^ 2) * cos α ^ 2)))) ↔ 1 < √3 * (cos β * z + σ * (sin β * √((1 - z ^ 2) * cos α ^ 2))) := by
    rw [show √3 * (cos β * (‖p‖ * z) + σ * (sin β * (‖p‖ * √((1 - z ^ 2) * cos α ^ 2)))) = ‖p‖ * (√3 * (cos β * z + σ * (sin β * √((1 - z ^ 2) * cos α ^ 2)))) by ring]
    exact lt_mul_iff_one_lt_right n
  simp only [Up, Mark, mem_ofPred_eq, Cand, q1, q2, p0, p1, a1, a2, hc, not_or, not_lt, hc', l, QU]
  tauto

/-- **A rectangle in the event**: heights in `(lo, hi)`, azimuths `θ` from `x` in `(A, Z)` without `[-q, q]`. -/
theorem cell_ge {σ β s lo hi A Z q : ℝ} (h0 : 0 ≤ lo) (hl : lo ≤ hi) (h1 : hi ≤ 1) (hA : -(π / 2) ≤ A) (hZ : Z ≤ π / 2)
    (h : ∀ z ∈ Ioo lo hi, ∀ θ ∈ Ioo A Z, q < |θ| → QU σ β s z (π / 2 + θ)) :
    (hi - lo) * ((Z - A) - max 0 (min Z q - max A (-q))) ≤ π * dir.real (Up σ β s ∩ {p | ht (ax 1) p ∈ Ioo lo hi}) := by
  have hπ := pi_pos
  let P : Set (ℝ × ℝ) := {q | q.1 ∈ Ioo lo hi ∧ QU σ β s q.1 q.2}
  have mP : MeasurableSet P := by
    have a1 : MeasurableSet {q : ℝ × ℝ | 1 < 3 * q.1 ^ 2} := measurableSet_lt (by fun_prop) (by fun_prop)
    have a2 : MeasurableSet {q : ℝ × ℝ | 1 < 3 * ((1 - q.1 ^ 2) * sin q.2 ^ 2)} := measurableSet_lt (by fun_prop) (by fun_prop)
    have a3 : MeasurableSet {q : ℝ × ℝ | 3 * ((1 - q.1 ^ 2) * cos (s + π / 2 - q.2) ^ 2) ≤ 1} := measurableSet_le (by fun_prop) (by fun_prop)
    have a4 : MeasurableSet {q : ℝ × ℝ | 3 * ((1 - q.1 ^ 2) * sin (s + π / 2 - q.2) ^ 2) ≤ 1} := measurableSet_le (by fun_prop) (by fun_prop)
    have a5 : MeasurableSet {q : ℝ × ℝ | 1 < √3 * (cos β * q.1 + σ * (sin β * √((1 - q.1 ^ 2) * cos q.2 ^ 2)))} := measurableSet_lt (by fun_prop) (by fun_prop)
    exact (measurable_fst measurableSet_Ioo).inter (a1.inter (a2.inter (a3.inter (a4.inter a5))))
  have key := polar fr' (A := Up σ β s ∩ {p | ht (ax 1) p ∈ Ioo lo hi}) ((m_up σ β s).inter (measurable_ht _ measurableSet_Ioo)) mP
    (fun z u => by
      have e : s + π / 2 - (u + π) = (s + π / 2 - u) - π := by ring
      simp only [P, QU, mem_ofPred_eq, e, cos_sub_pi, sin_sub_pi, sin_add_pi, cos_add_pi, neg_sq])
    (fun p hp α hα => by
      simp only [mem_inter_iff, mem_ofPred_eq, P, char_up hp hα]; tauto)
  set J : Set ℝ := Ioo (π / 2 + A) (π / 2 + Z) \ Icc (π / 2 + max A (-q)) (π / 2 + min Z q) with hJ
  have mJ : MeasurableSet J := measurableSet_Ioo.diff measurableSet_Icc
  have sJ : J ⊆ Ioc 0 π := fun u hu => ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
  have low : ENNReal.ofReal (hi - lo) * volume J ≤ ∫⁻ u in Ioc 0 π, volume {z | z ∈ Icc (0:ℝ) 1 ∧ (z, u) ∈ P} := by
    refine le_trans ?_ (lintegral_mono_set sJ)
    rw [← setLIntegral_const]
    refine setLIntegral_mono' mJ fun u hu => ?_
    rw [← Real.volume_Ioo]
    refine measure_mono fun z hz => ⟨⟨h0.trans hz.1.le, hz.2.le.trans h1⟩, hz, ?_⟩
    have := h z hz (u - π / 2) ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩ (by
      by_contra n
      have n := abs_le.1 (not_lt.1 n)
      refine hu.2 ⟨?_, ?_⟩
      · rw [← le_sub_iff_add_le']; exact max_le (by linarith [hu.1.1]) n.1
      · rw [← sub_le_iff_le_add']; exact le_min (by linarith [hu.1.2]) n.2)
    rwa [show π / 2 + (u - π / 2) = u by ring] at this
  have vol : ENNReal.ofReal ((Z - A) - max 0 (min Z q - max A (-q))) ≤ volume J := by
    refine le_trans ?_ le_measure_diff
    rw [Real.volume_Ioo, Real.volume_Icc, ENNReal.ofReal_sub _ (le_max_left _ _)]
    refine tsub_le_tsub (ENNReal.ofReal_le_ofReal (by linarith)) (le_of_eq ?_)
    rw [show π / 2 + min Z q - (π / 2 + max A (-q)) = min Z q - max A (-q) by ring]
    rcases le_total 0 (min Z q - max A (-q)) with g | g
    · rw [max_eq_right g]
    · rw [max_eq_left g, ENNReal.ofReal_of_nonpos g, ENNReal.ofReal_zero]
  have fin := (mul_le_mul_right vol (ENNReal.ofReal (hi - lo))).trans low
  rw [← key, ← ENNReal.ofReal_mul (by linarith)] at fin
  have k5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) fin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le] at k5
  exact (le_max_left _ 0).trans (ENNReal.toReal_ofReal'.symm.le.trans k5)

end ExcludedRows
