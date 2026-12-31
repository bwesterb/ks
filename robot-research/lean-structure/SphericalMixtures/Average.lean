import SphericalMixtures.Core

/-! # Seven directions replace the average over the sphere -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares Finset

namespace SphericalMixtures

abbrev Axes := OrthonormalBasis (Fin 3) ℝ E

/-- The coordinates of the unit vector along `v`. -/
noncomputable def co (b : Axes) (v : E) (i : Fin 3) : ℝ := ⟪b i, v⟫_ℝ / ‖v‖

theorem inner_co (b : Axes) (u v : E) : ⟪u, v⟫_ℝ = ⟪b 0, u⟫_ℝ * ⟪b 0, v⟫_ℝ + ⟪b 1, u⟫_ℝ * ⟪b 1, v⟫_ℝ + ⟪b 2, u⟫_ℝ * ⟪b 2, v⟫_ℝ := by
  rw [← b.sum_inner_mul_inner u v, Fin.sum_univ_three]; simp only [real_inner_comm u]

theorem co_sq (b : Axes) {v : E} (hv : v ≠ 0) : co b v 0 ^ 2 + co b v 1 ^ 2 + co b v 2 ^ 2 = 1 := by
  have h := inner_co b v v
  rw [real_inner_self_eq_norm_sq] at h
  have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  unfold co; field_simp; linarith

theorem co_mul (b : Axes) {u v : E} (h : ⟪u, v⟫_ℝ = 0) : co b u 0 * co b v 0 + co b u 1 * co b v 1 + co b u 2 * co b v 2 = 0 := by
  rw [inner_co b] at h
  have : co b u 0 * co b v 0 + co b u 1 * co b v 1 + co b u 2 * co b v 2 = (⟪b 0, u⟫_ℝ * ⟪b 0, v⟫_ℝ + ⟪b 1, u⟫_ℝ * ⟪b 1, v⟫_ℝ + ⟪b 2, u⟫_ℝ * ⟪b 2, v⟫_ℝ) / (‖u‖ * ‖v‖) := by
    unfold co; ring
  rw [this, h, zero_div]

/-- The squared projection in coordinates. -/
theorem cosSq_co (b : Axes) (r : Fin 3 → ℝ) (v : E) :
    cosSq (r 0 • b 0 + r 1 • b 1 + r 2 • b 2) v = (r 0 * co b v 0 + r 1 * co b v 1 + r 2 * co b v 2) ^ 2 / (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) := by
  have n : ‖r 0 • b 0 + r 1 • b 1 + r 2 • b 2‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_co b]
    simp [inner_add_right, inner_smul_right, b.inner_eq_ite]; ring
  unfold cosSq co
  rw [n]; simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, div_pow, div_div, mul_comm (‖v‖ ^ 2)]

theorem cosSq_axis (b : Axes) (i : Fin 3) (v : E) : cosSq (b i) v = co b v i ^ 2 := by
  unfold cosSq co; rw [b.norm_eq_one, div_pow]; ring

/-- Coordinates of the seven directions: the axes and the diagonals of the cube. -/
def seven : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]]
/-- Their weights. -/
noncomputable def weight : Fin 7 → ℝ := ![2 / 15, 2 / 15, 2 / 15, 3 / 20, 3 / 20, 3 / 20, 3 / 20]
/-- The directions. -/
noncomputable def dirs (b : Axes) (j : Fin 7) : E := seven j 0 • b 0 + seven j 1 • b 1 + seven j 2 • b 2

theorem dirs_zero (b : Axes) : dirs b 0 = b 0 := by simp [dirs, seven]

theorem dirs_ne (b : Axes) (j : Fin 7) : dirs b j ≠ 0 := by
  intro h
  have n : ⟪dirs b j, dirs b j⟫_ℝ = seven j 0 ^ 2 + seven j 1 ^ 2 + seven j 2 ^ 2 := by
    rw [inner_co b]; simp [dirs, inner_add_right, inner_smul_right, b.inner_eq_ite]; ring
  rw [h, inner_zero_left] at n
  fin_cases j <;> norm_num [seven] at n

theorem weight_pos (j : Fin 7) : 0 < weight j := by fin_cases j <;> norm_num [weight]
theorem weight_sum : ∑ j, weight j = 1 := by simp [Fin.sum_univ_succ, weight]; norm_num

/-- **The mixed fourth moment is 1/15**: the average of the product of two marginals at a right angle. -/
theorem average_mul (b : Axes) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (h : ⟪u, v⟫_ℝ = 0) (s t : ℝ) :
    ∑ j, weight j * (((1 - s) / 3 + s * cosSq (dirs b j) u) * ((1 - t) / 3 + t * cosSq (dirs b j) v)) = 1 / 9 - 2 * (s * t) / 45 := by
  have A := co_sq b hu; have B := co_sq b hv; have C := co_mul b h
  simp only [dirs, cosSq_co]
  generalize co b u 0 = a0 at *; generalize co b u 1 = a1 at *; generalize co b u 2 = a2 at *
  generalize co b v 0 = b0 at *; generalize co b v 1 = b1 at *; generalize co b v 2 = b2 at *
  simp only [Fin.sum_univ_succ, weight, seven]
  simp
  norm_num
  linear_combination ((1 - t) * s / 9 + s * t / 15 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2)) * A + ((1 - s) * t / 9 + s * t / 15) * B + 2 * s * t / 15 * (a0 * b0 + a1 * b1 + a2 * b2) * C

/-- The three axes give the uniform point. -/
theorem average_axes (b : Axes) {v : E} (hv : v ≠ 0) (s : ℝ) : ∑ i : Fin 3, (1 / 3 : ℝ) * ((1 - s) / 3 + s * cosSq (b i) v) = 1 / 3 := by
  simp only [cosSq_axis, Fin.sum_univ_three]; linear_combination s / 3 * co_sq b hv

/-- Every unit vector is the first of three axes. -/
theorem exists_axes {u : E} (hu : ‖u‖ = 1) : ∃ b : Axes, b 0 = u := by
  have := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E) (ι := Fin 3) (by simp) (v := fun _ => u) (s := {0})
    (by constructor
        · intro i; exact hu
        · rintro ⟨i, hi⟩ ⟨j, hj⟩ ne; simp at hi hj; exact absurd (Subtype.ext (hi.trans hj.symm)) ne)
  obtain ⟨b, hb⟩ := this
  exact ⟨b, hb 0 rfl⟩

/-- Every direction lies on a circle `c • u + s • e` through `u`. -/
theorem exists_circle {u : E} (hu : ‖u‖ = 1) {w : E} (hw : ‖w‖ = 1) : ∃ (b : Axes) (c s : ℝ), b 0 = u ∧ c ^ 2 + s ^ 2 = 1 ∧ w = c • b 0 + s • b 1 := by
  by_cases h : w - ⟪u, w⟫_ℝ • u = 0
  · obtain ⟨b, hb⟩ := exists_axes hu
    have e := sub_eq_zero.1 h
    refine ⟨b, ⟪u, w⟫_ℝ, 0, hb, ?_, by rw [hb, zero_smul, add_zero]; exact e⟩
    have := congrArg norm e
    rw [hw, norm_smul, hu, mul_one, Real.norm_eq_abs] at this
    rw [← sq_abs, ← this]; norm_num
  · set z := w - ⟪u, w⟫_ℝ • u
    have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h
    have uz : ⟪u, z⟫_ℝ = 0 := by simp [z, inner_sub_right, inner_smul_right, hu]
    let e := ‖z‖⁻¹ • z
    have he : ‖e‖ = 1 := by simp [e, norm_smul, hz]
    have ue : ⟪u, e⟫_ℝ = 0 := by simp [e, inner_smul_right, uz]
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E) (ι := Fin 3) (by simp) (v := ![u, e, 0]) (s := {0, 1})
      (by constructor
          · rintro ⟨i, hi⟩; simp at hi; rcases hi with rfl | rfl <;> simp [hu, he]
          · rintro ⟨i, hi⟩ ⟨j, hj⟩ ne; simp at hi hj
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all [real_inner_comm])
    have b0 : b 0 = u := by simpa using hb 0 (by simp)
    have b1 : b 1 = e := by simpa using hb 1 (by simp)
    have ew : w = ⟪u, w⟫_ℝ • b 0 + ‖z‖ • b 1 := by
      rw [b0, b1]; simp only [e, smul_smul, mul_inv_cancel₀ hz, one_smul, z]; abel
    refine ⟨b, ⟪u, w⟫_ℝ, ‖z‖, b0, ?_, ew⟩
    have : ⟪w, w⟫_ℝ = ⟪u, w⟫_ℝ ^ 2 + ‖z‖ ^ 2 := by
      conv_lhs => rw [ew]
      rw [inner_co b]; simp [inner_add_right, inner_smul_right, b.inner_eq_ite]; ring
    rw [← this, real_inner_self_eq_norm_sq, hw]; norm_num

theorem cosSq_circle (b : Axes) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (v : E) : cosSq (c • b 0 + s • b 1) v = (c * co b v 0 + s * co b v 1) ^ 2 := by
  have := cosSq_co b ![c, s, 0] v
  simpa [h] using this

theorem circle_ne (b : Axes) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : c • b 0 + s • b 1 ≠ 0 := by
  intro e
  have : ⟪c • b 0 + s • b 1, c • b 0 + s • b 1⟫_ℝ = c ^ 2 + s ^ 2 := by rw [inner_co b]; simp [inner_add_right, inner_smul_right, b.inner_eq_ite]; ring
  rw [e, inner_zero_left] at this; linarith

theorem cosSq_smul {r : ℝ} (hr : r ≠ 0) (u v : E) : cosSq (r • u) v = cosSq u v := by
  unfold cosSq; rw [inner_smul_left, norm_smul]; simp only [RCLike.conj_to_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

end SphericalMixtures
