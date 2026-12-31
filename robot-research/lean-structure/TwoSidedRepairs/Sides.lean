import ActivePairs.Arcs
import TwoSidedRepairs.Circle

/-!
# Directions with their sides (056ae, introduction and section 3)

`NineRequired.exists_dir` gives directions on the circle and their distances.  Here also: for a ray `h` at a right angle to `v`, the plane at a
right angle to `h` cuts the circle into two halves, and the sign of `⟪h, y⟫ ⟪v, y⟫` tells in which half the direction of `y` lies.
-/

open MeasureTheory Metric Set Real
open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeSquares NineRequired

namespace TwoSidedRepairs

/-- `cos (2π r)` tells whether `r` is less than a quarter from a whole number. -/
theorem cos_quarter (r : ℝ) : (0 < cos (2 * π * r) → ‖(r : UnitAddCircle)‖ < 1 / 4) ∧ (cos (2 * π * r) < 0 → 1 / 4 < ‖(r : UnitAddCircle)‖) ∧
    (cos (2 * π * r) = 0 → ‖(r : UnitAddCircle)‖ = 1 / 4) := by
  have hπ := pi_pos
  have h1 := abs_sub_round r
  have e1 : cos (2 * π * r) = cos (2 * π * |r - round r|) := by
    have : 2 * π * |r - round r| = |2 * π * (r - round r)| := by rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
    rw [this, cos_abs, show 2 * π * (r - round r) = 2 * π * r - (round r : ℤ) * (2 * π) by ring, cos_sub_int_mul_two_pi]
  rw [UnitAddCircle.norm_eq, e1]
  have h0 := abs_nonneg (r - round r)
  generalize |r - round r| = s at *
  have q : 2 * π * (1 / 4) = π / 2 := by ring
  have c1 : s < 1 / 4 → 0 < cos (2 * π * s) := fun h => cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have c2 : 1 / 4 < s → cos (2 * π * s) < 0 := fun h => cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  have c3 : s = 1 / 4 → cos (2 * π * s) = 0 := fun h => by rw [h, q, cos_pi_div_two]
  rcases lt_trichotomy s (1 / 4) with h | h | h
  · have := c1 h; exact ⟨fun _ => h, fun k => by linarith, fun k => by linarith⟩
  · have := c3 h; exact ⟨fun k => by linarith, fun k => by linarith, fun _ => h⟩
  · have := c2 h; exact ⟨fun k => by linarith, fun _ => h, fun k => by linarith⟩

/-- **Directions and poles.** -/
theorem exists_dir_pole {v : E} (hv : v ≠ 0) : ∃ dir pole : E → UnitAddCircle, (∀ a b : E, a ≠ 0 → b ≠ 0 → ⟪a, b⟫_ℝ = 0 →
    0 < cosSq v a → 0 < cosSq v b → cosSq v a + cosSq v b ≤ 1 → ‖dir b - dir a‖ = D (cosSq v a) (cosSq v b) / 2) ∧
    ∀ h y : E, h ≠ 0 → ⟪v, h⟫_ℝ = 0 → y ≠ 0 → cosSq v y < 1 →
      (0 < ⟪h, y⟫_ℝ * ⟪v, y⟫_ℝ → ‖dir y - pole h‖ < 1 / 4) ∧ (⟪h, y⟫_ℝ * ⟪v, y⟫_ℝ < 0 → 1 / 4 < ‖dir y - pole h‖) ∧
        (⟪h, y⟫_ℝ = 0 → ‖dir y - pole h‖ = 1 / 4) := by
  obtain ⟨e, he⟩ := CapCircles.exists_frame hv
  let s : E → ℝ := fun a => if 0 < ⟪e 0, a⟫_ℝ then 1 else -1
  let z : E → ℂ := fun a => ⟨s a * ⟪e 1, a⟫_ℝ, s a * ⟪e 2, a⟫_ℝ⟩
  let q : E → ℂ := fun a => ⟨⟪e 1, a⟫_ℝ, ⟪e 2, a⟫_ℝ⟩
  have hco : ∀ a, cosSq v a = ⟪e 0, a⟫_ℝ ^ 2 / ‖a‖ ^ 2 := fun a => by
    rw [← CapCircles.cosSq_unit hv, ← he]; unfold cosSq; rw [e.orthonormal.1 0]; ring
  have hsq : ∀ a, s a ^ 2 = 1 := fun a => by simp only [s]; split_ifs <;> norm_num
  have hsa : ∀ a, s a * ⟪e 0, a⟫_ℝ = |⟪e 0, a⟫_ℝ| := fun a => by
    simp only [s]; split_ifs with h
    · rw [abs_of_pos h, one_mul]
    · rw [abs_of_nonpos (not_lt.1 h)]; ring
  have hsum : ∀ a, ⟪e 0, a⟫_ℝ ^ 2 + (⟪e 1, a⟫_ℝ ^ 2 + ⟪e 2, a⟫_ℝ ^ 2) = ‖a‖ ^ 2 := fun a => by
    have := e.sum_sq_norm_inner_right a
    rw [Fin.sum_univ_three] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    linarith
  have h0 : ∀ a, a ≠ 0 → |⟪e 0, a⟫_ℝ| = ‖a‖ * √(cosSq v a) := fun a ha => by
    have hn := norm_pos_iff.2 ha
    rw [hco, sqrt_div (sq_nonneg _), sqrt_sq_eq_abs, sqrt_sq hn.le]; field_simp
  have hz : ∀ a, a ≠ 0 → ‖z a‖ = ‖a‖ * √(1 - cosSq v a) := fun a ha => by
    have hn := norm_pos_iff.2 ha
    have : 1 - cosSq v a = (⟪e 1, a⟫_ℝ ^ 2 + ⟪e 2, a⟫_ℝ ^ 2) / ‖a‖ ^ 2 := by
      rw [hco, eq_div_iff (by positivity)]; field_simp; linarith [hsum a]
    rw [this, sqrt_div (by positivity), sqrt_sq hn.le, Complex.norm_def, Complex.normSq_apply]
    field_simp
    congr 1
    simp only [z]
    linear_combination (⟪e 1, a⟫_ℝ ^ 2 + ⟪e 2, a⟫_ℝ ^ 2) * hsq a
  have hin : ∀ a b, ⟪a, b⟫_ℝ = ⟪e 0, a⟫_ℝ * ⟪e 0, b⟫_ℝ + (⟪e 1, a⟫_ℝ * ⟪e 1, b⟫_ℝ + ⟪e 2, a⟫_ℝ * ⟪e 2, b⟫_ℝ) := fun a b => by
    have := e.sum_inner_mul_inner a b
    rw [Fin.sum_univ_three] at this
    simp only [real_inner_comm (e _) a] at this ⊢
    linarith
  have hev : ∀ a, ⟪v, a⟫_ℝ = ‖v‖ * ⟪e 0, a⟫_ℝ := fun a => by
    have hn := norm_pos_iff.2 hv
    rw [he, real_inner_smul_left]; field_simp
  have carg : ∀ a b : ℂ, cos (a.arg - b.arg) * (‖a‖ * ‖b‖) = a.re * b.re + a.im * b.im := fun a b => by
    have e1 := Complex.norm_mul_cos_arg a
    have e2 := Complex.norm_mul_sin_arg a
    have e3 := Complex.norm_mul_cos_arg b
    have e4 := Complex.norm_mul_sin_arg b
    rw [cos_sub, ← e1, ← e2, ← e3, ← e4]; ring
  have hπ := pi_pos
  refine ⟨fun a => (((z a).arg / (2 * π) : ℝ) : UnitAddCircle), fun a => (((q a).arg / (2 * π) : ℝ) : UnitAddCircle),
    fun a b ha hb hab pa pb hs => ?_, fun h y hh h00 hy hy1 => ?_⟩
  · have hna := norm_pos_iff.2 ha
    have hnb := norm_pos_iff.2 hb
    rw [hin] at hab
    have ca : cos ((z b).arg - (z a).arg) * (√(1 - cosSq v a) * √(1 - cosSq v b)) = -(√(cosSq v a) * √(cosSq v b)) := by
      have h1 : cos ((z b).arg - (z a).arg) * (‖z b‖ * ‖z a‖) = -(|⟪e 0, a⟫_ℝ| * |⟪e 0, b⟫_ℝ|) := by
        rw [carg, ← hsa, ← hsa]
        simp only [z]
        linear_combination (s a * s b) * hab
      rw [hz a ha, hz b hb, h0 a ha, h0 b hb] at h1
      have : (‖a‖ * ‖b‖) ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      linear_combination h1
    have p1 : 0 < √(1 - cosSq v a) * √(1 - cosSq v b) :=
      mul_pos (sqrt_pos.2 (by linarith)) (sqrt_pos.2 (by linarith))
    have hcos : cos (π * D (cosSq v a) (cosSq v b)) = cos ((z b).arg - (z a).arg) :=
      mul_right_cancel₀ p1.ne' ((cos_D pa pb hs).trans ca.symm)
    obtain ⟨k, hk⟩ := (Real.cos_eq_cos_iff).1 hcos
    set δ := D (cosSq v a) (cosSq v b)
    have d1 : δ ≤ 1 := D_le_one _ _
    have d0 : 1 / 2 ≤ δ := D_ge_half _ _
    have nrm : ‖((δ / 2 : ℝ) : UnitAddCircle)‖ = δ / 2 := by
      rw [nrm (by rw [abs_of_nonneg (by linarith)]; linarith), abs_of_nonneg (by linarith)]
    have zk : ((k : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
    change ‖(((z b).arg / (2 * π) : ℝ) : UnitAddCircle) - (((z a).arg / (2 * π) : ℝ) : UnitAddCircle)‖ = _
    rw [← AddCircle.coe_sub]
    rcases hk with hk | hk
    · have : (z b).arg / (2 * π) - (z a).arg / (2 * π) = k + δ / 2 := by
        rw [← sub_div, hk]; field_simp
      rw [this, AddCircle.coe_add, zk, zero_add, nrm]
    · have : (z b).arg / (2 * π) - (z a).arg / (2 * π) = k - δ / 2 := by
        rw [← sub_div, hk]; field_simp
      rw [this, AddCircle.coe_sub, zk, zero_sub, norm_neg, nrm]
  · have hvn := norm_pos_iff.2 hv
    have hhn := norm_pos_iff.2 hh
    have hyn := norm_pos_iff.2 hy
    have k0 : ⟪e 0, h⟫_ℝ = 0 := by
      rw [hev] at h00; exact (mul_eq_zero.1 h00).resolve_left hvn.ne'
    have nq : 0 < ‖q h‖ := by
      rw [norm_pos_iff]; intro hq
      have q1 : ⟪e 1, h⟫_ℝ = 0 := congrArg Complex.re hq
      have q2 : ⟪e 2, h⟫_ℝ = 0 := congrArg Complex.im hq
      have := hsum h
      rw [k0, q1, q2] at this
      have : 0 < ‖h‖ ^ 2 := by positivity
      linarith
    have nz : 0 < ‖z y‖ := by rw [hz y hy]; exact mul_pos hyn (sqrt_pos.2 (by linarith))
    have key : cos ((z y).arg - (q h).arg) * (‖z y‖ * ‖q h‖) = s y * ⟪h, y⟫_ℝ := by
      rw [carg, hin h y, k0]; simp only [z, q]; ring
    have pp := mul_pos nz nq
    have e5 : (z y).arg - (q h).arg = 2 * π * ((z y).arg / (2 * π) - (q h).arg / (2 * π)) := by field_simp
    rw [e5] at key
    have C := cos_quarter ((z y).arg / (2 * π) - (q h).arg / (2 * π))
    change (_ → ‖(((z y).arg / (2 * π) : ℝ) : UnitAddCircle) - (((q h).arg / (2 * π) : ℝ) : UnitAddCircle)‖ < _) ∧
      (_ → _ < ‖(((z y).arg / (2 * π) : ℝ) : UnitAddCircle) - (((q h).arg / (2 * π) : ℝ) : UnitAddCircle)‖) ∧
      (_ → ‖(((z y).arg / (2 * π) : ℝ) : UnitAddCircle) - (((q h).arg / (2 * π) : ℝ) : UnitAddCircle)‖ = _)
    rw [← AddCircle.coe_sub]
    have sg : ∀ r : ℝ, r * ⟪v, y⟫_ℝ = (s y * r) * (‖v‖ * |⟪e 0, y⟫_ℝ|) := fun r => by
      rw [hev, ← hsa]; linear_combination -(r * ‖v‖ * ⟪e 0, y⟫_ℝ) * hsq y
    have nn : 0 ≤ ‖v‖ * |⟪e 0, y⟫_ℝ| := by positivity
    refine ⟨fun k => C.1 ?_, fun k => C.2.1 ?_, fun k => C.2.2 ?_⟩
    · rw [sg] at k
      exact (mul_pos_iff_of_pos_right pp).1 (by rw [key]; exact pos_of_mul_pos_left k nn)
    · rw [sg] at k
      by_contra hc
      have := mul_nonneg (not_lt.1 hc) pp.le
      rw [key] at this
      linarith [mul_nonneg this nn]
    · rw [k, mul_zero] at key
      exact (mul_eq_zero.1 key).resolve_right pp.ne'

end TwoSidedRepairs
