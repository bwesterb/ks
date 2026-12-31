import CapCircles.Cover

/-!
# Directions around `v` and their distance for two rays at a right angle (027b)

`D c d` is the distance, in units of half a turn, between the horizontal directions of two orthogonal rays with squared cosines
`c`, `d` to the vertical `v`, both pointing upwards.
-/

open Real
open scoped InnerProductSpace
open TriangleRules ThreeSquares

namespace NineRequired

open Classical in
/-- `D(c, d) = 1/2 + arctan √(c d / (1 - c - d)) / π`; it is 1 for `c + d = 1` with `c, d > 0`. -/
noncomputable def D (c d : ℝ) : ℝ :=
  if c + d = 1 ∧ 0 < c ∧ 0 < d then 1 else 1 / 2 + arctan √(c * d / (1 - c - d)) / π

theorem D_le_one (c d : ℝ) : D c d ≤ 1 := by
  unfold D; split_ifs
  · rfl
  · have := (arctan_lt_pi_div_two √(c * d / (1 - c - d))).le
    have : arctan √(c * d / (1 - c - d)) / π ≤ 1 / 2 := by rw [div_le_iff₀ pi_pos]; linarith
    linarith

theorem D_ge_half (c d : ℝ) : 1 / 2 ≤ D c d := by
  unfold D; split_ifs
  · norm_num
  · have : 0 ≤ arctan √(c * d / (1 - c - d)) / π := div_nonneg (arctan_nonneg.2 (sqrt_nonneg _)) pi_pos.le
    linarith

theorem D_comm (c d : ℝ) : D c d = D d c := by
  unfold D
  rw [mul_comm c d, show 1 - c - d = 1 - d - c by ring]
  simp only [add_comm c d, and_comm (a := 0 < c)]

theorem cos_D {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : c + d ≤ 1) :
    cos (π * D c d) * (√(1 - c) * √(1 - d)) = -(√c * √d) := by
  have c1 : 0 < 1 - c := by linarith
  have d1 : 0 < 1 - d := by linarith
  unfold D
  split_ifs with h1
  · rw [mul_one, cos_pi, show 1 - c = d by linarith [h1.1], show 1 - d = c by linarith [h1.1]]; ring
  · have h2 : 0 < 1 - c - d := by
      rcases h.lt_or_eq with h | h
      · linarith
      · exact absurd ⟨h, hc, hd⟩ h1
    rw [show π * (1 / 2 + arctan √(c * d / (1 - c - d)) / π) = arctan √(c * d / (1 - c - d)) + π / 2 by
      field_simp; ring, cos_add_pi_div_two, sin_arctan, sq_sqrt (by positivity),
      show 1 + c * d / (1 - c - d) = (1 - c) * (1 - d) / (1 - c - d) by field_simp; ring,
      sqrt_div (by positivity), sqrt_div (by positivity), sqrt_mul c1.le, sqrt_mul hc.le]
    have := sqrt_pos.2 c1; have := sqrt_pos.2 d1; have := sqrt_pos.2 h2
    field_simp

/-- **Horizontal directions.**  Every ray that is neither vertical nor horizontal has a direction on the circle of length 1, and
two such rays at a right angle have directions at distance `D / 2`. -/
theorem exists_dir {v : E} (hv : v ≠ 0) : ∃ dir : E → UnitAddCircle, ∀ a b : E, a ≠ 0 → b ≠ 0 → ⟪a, b⟫_ℝ = 0 →
    0 < cosSq v a → 0 < cosSq v b → cosSq v a + cosSq v b ≤ 1 →
      ‖dir b - dir a‖ = D (cosSq v a) (cosSq v b) / 2 := by
  obtain ⟨e, he⟩ := CapCircles.exists_frame hv
  let s : E → ℝ := fun a => if 0 < ⟪e 0, a⟫_ℝ then 1 else -1
  let z : E → ℂ := fun a => ⟨s a * ⟪e 1, a⟫_ℝ, s a * ⟪e 2, a⟫_ℝ⟩
  refine ⟨fun a => (((z a).arg / (2 * π) : ℝ) : UnitAddCircle), fun a b ha hb hab pa pb hs => ?_⟩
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
  have hin : ⟪e 0, a⟫_ℝ * ⟪e 0, b⟫_ℝ + (⟪e 1, a⟫_ℝ * ⟪e 1, b⟫_ℝ + ⟪e 2, a⟫_ℝ * ⟪e 2, b⟫_ℝ) = 0 := by
    have := e.sum_inner_mul_inner a b
    rw [Fin.sum_univ_three, hab] at this
    simp only [real_inner_comm (e _) a] at this ⊢
    linarith
  have hna := norm_pos_iff.2 ha
  have hnb := norm_pos_iff.2 hb
  have ca : cos ((z b).arg - (z a).arg) * (√(1 - cosSq v a) * √(1 - cosSq v b)) = -(√(cosSq v a) * √(cosSq v b)) := by
    have e1 := Complex.norm_mul_cos_arg (z a)
    have e2 := Complex.norm_mul_sin_arg (z a)
    have e3 := Complex.norm_mul_cos_arg (z b)
    have e4 := Complex.norm_mul_sin_arg (z b)
    have h1 : cos ((z b).arg - (z a).arg) * (‖z a‖ * ‖z b‖) = -(|⟪e 0, a⟫_ℝ| * |⟪e 0, b⟫_ℝ|) := by
      rw [cos_sub, show (cos (z b).arg * cos (z a).arg + sin (z b).arg * sin (z a).arg) * (‖z a‖ * ‖z b‖) =
        (‖z a‖ * cos (z a).arg) * (‖z b‖ * cos (z b).arg) + (‖z a‖ * sin (z a).arg) * (‖z b‖ * sin (z b).arg) by ring,
        e1, e2, e3, e4, ← hsa, ← hsa]
      simp only [z]
      linear_combination (s a * s b) * hin
    rw [hz a ha, hz b hb, h0 a ha, h0 b hb] at h1
    have : (‖a‖ * ‖b‖) ≠ 0 := by positivity
    apply mul_left_cancel₀ this
    linear_combination h1
  have p1 : 0 < √(1 - cosSq v a) * √(1 - cosSq v b) :=
    mul_pos (sqrt_pos.2 (by linarith)) (sqrt_pos.2 (by linarith))
  have hcos : cos (π * D (cosSq v a) (cosSq v b)) = cos ((z b).arg - (z a).arg) :=
    mul_right_cancel₀ p1.ne' ((cos_D pa pb hs).trans ca.symm)
  obtain ⟨k, hk⟩ := (Real.cos_eq_cos_iff).1 hcos
  have hπ := pi_pos
  set δ := D (cosSq v a) (cosSq v b)
  have d1 : δ ≤ 1 := D_le_one _ _
  have d0 : 1 / 2 ≤ δ := D_ge_half _ _
  have nrm : ‖((δ / 2 : ℝ) : UnitAddCircle)‖ = δ / 2 := by
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by rw [abs_one, abs_of_nonneg (by linarith)]; linarith),
      abs_of_nonneg (by linarith)]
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

end NineRequired
