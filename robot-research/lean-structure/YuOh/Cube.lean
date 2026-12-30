import YuOh.Moment

/-! Four rays with all `cos² ≤ 1/9` are the body diagonals of a cube; the inner rays in these axes. -/

open scoped InnerProductSpace

namespace YuOh

open TriangleRules Interval

set_option maxHeartbeats 2000000 in
/-- Unit vectors with inner products `1/3` with the first and `-1/3` among the others: a frame. -/
theorem frame_gram {t : Fin 4 → E} (h1 : ∀ i, ‖t i‖ = 1) (h01 : ⟪t 0, t 1⟫_ℝ = 1 / 3)
    (h02 : ⟪t 0, t 2⟫_ℝ = 1 / 3) (h03 : ⟪t 0, t 3⟫_ℝ = 1 / 3) (h12 : ⟪t 1, t 2⟫_ℝ = -1 / 3)
    (h13 : ⟪t 1, t 3⟫_ℝ = -1 / 3) (h23 : ⟪t 2, t 3⟫_ℝ = -1 / 3) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, t i = (√3)⁻¹ • U (toE (cube (diag i))) := by
  have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s0 : √3 ≠ 0 := by positivity
  have h1' : ∀ i, ⟪t i, t i⟫_ℝ = 1 := fun i => inner_self_one (h1 i)
  have h10 := (real_inner_comm (t 0) (t 1)).trans h01
  have h20 := (real_inner_comm (t 0) (t 2)).trans h02
  have h30 := (real_inner_comm (t 0) (t 3)).trans h03
  have h21 := (real_inner_comm (t 1) (t 2)).trans h12
  have h31 := (real_inner_comm (t 1) (t 3)).trans h13
  have h32 := (real_inner_comm (t 2) (t 3)).trans h23
  let e : Fin 3 → E := ![(√3 / 4) • (t 0 - t 1 + t 2 + t 3), (√3 / 4) • (t 0 + t 1 - t 2 + t 3),
    (√3 / 4) • (t 0 + t 1 + t 2 - t 3)]
  have ho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, h1', h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31,
        h32, -inner_self_eq_norm_sq_to_K] <;>
      nlinarith [s3]
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range e) := by
    rw [ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)]
  let b := OrthonormalBasis.mk ho hs
  have hb : ∀ k, b k = e k := fun k => by simp [b]
  refine ⟨b.repr.symm, fun i => ?_⟩
  rw [← map_smul, LinearIsometryEquiv.eq_symm_apply]
  ext k
  rw [b.repr_apply_apply, hb]
  fin_cases i <;> fin_cases k <;>
    simp [e, real_inner_smul_left, inner_add_left, inner_sub_left, h1', h01, h02, h03, h12, h13, h23,
      h10, h20, h30, h21, h31, h32, toE, cube, diag,  -inner_self_eq_norm_sq_to_K] <;>
    field_simp <;> nlinarith [s3]

/-- **Four nonzero vectors with all `cos² ≤ 1/9` are the body diagonals of a cube**, in the given order. -/
theorem cube_of_le {y : Fin 4 → E} (h0 : ∀ i, y i ≠ 0) (h : ∀ i j, i ≠ j → csq (y i) (y j) ≤ 1 / 9) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, ∃ r : ℝ, r ≠ 0 ∧ y i = r • U (toE (cube (diag i))) := by
  obtain ⟨ε, he, hg⟩ := simplex (fun i => hat (y i)) (fun i => hat_norm (h0 i)) (dependent _)
    (fun i j hij => by
      have h2 := h i j hij
      rw [csq_hat, ← sq_abs] at h2
      have := abs_nonneg ⟪hat (y i), hat (y j)⟫_ℝ
      norm_num
      nlinarith)
  let δ : Fin 4 → ℝ := ![-ε 0, ε 1, ε 2, ε 3]
  have hd : ∀ i, δ i = 1 ∨ δ i = -1 := by
    intro i; fin_cases i
    · rcases he 0 with h | h <;> simp [δ, h]
    · exact he 1
    · exact he 2
    · exact he 3
  have hg' : ∀ i j, i ≠ j → ⟪ε i • hat (y i), ε j • hat (y j)⟫_ℝ = -1 / 3 := fun i j hij => by
    have := hg i j hij; norm_num at this; linarith
  obtain ⟨U, hU⟩ := frame_gram (t := fun i => δ i • hat (y i))
    (fun i => by rcases hd i with h | h <;> simp [h, hat_norm (h0 i)])
    (by have := hg' 0 1 (by decide); simp only [δ, Matrix.cons_val, neg_smul, inner_neg_left, this]; norm_num)
    (by have := hg' 0 2 (by decide); simp only [δ, Matrix.cons_val, neg_smul, inner_neg_left, this]; norm_num)
    (by have := hg' 0 3 (by decide); simp only [δ, Matrix.cons_val, neg_smul, inner_neg_left, this]; norm_num)
    (hg' 1 2 (by decide)) (hg' 1 3 (by decide)) (hg' 2 3 (by decide))
  refine ⟨U, fun i => ⟨‖y i‖ * δ i * (√3)⁻¹, ?_, ?_⟩⟩
  · have : δ i ≠ 0 := by rcases hd i with h | h <;> rw [h] <;> norm_num
    have := norm_ne_zero_iff.2 (h0 i)
    positivity
  · rw [mul_smul, ← hU i, smul_smul]
    have : ‖y i‖ * δ i * δ i = ‖y i‖ := by rcases hd i with h | h <;> rw [h] <;> ring
    rw [this, hat, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (h0 i)), one_smul]

/-! ### Coordinates in the axes -/

theorem line_iff {U : E ≃ₗᵢ[ℝ] E} {v : E} {z : ℤ × ℤ × ℤ} :
    (∃ r : ℝ, v = r • U (toE z)) ↔
      ∃ r : ℝ, U.symm v 0 = r * z.1 ∧ U.symm v 1 = r * z.2.1 ∧ U.symm v 2 = r * z.2.2 := by
  refine exists_congr fun r => ?_
  rw [← map_smul, ← LinearIsometryEquiv.symm_apply_eq]
  constructor
  · intro h; rw [h]; simp [toE]
  · rintro ⟨h0, h1, h2⟩
    ext k; fin_cases k <;> simp [toE, h0, h1, h2]

theorem inner_symm (U : E ≃ₗᵢ[ℝ] E) (v w : E) : ⟪v, w⟫_ℝ =
    U.symm v 0 * U.symm w 0 + U.symm v 1 * U.symm w 1 + U.symm v 2 * U.symm w 2 := by
  rw [← inner_eq, LinearIsometryEquiv.inner_map_map]

theorem symm_ne {U : E ≃ₗᵢ[ℝ] E} {v : E} (h : v ≠ 0) :
    U.symm v 0 ≠ 0 ∨ U.symm v 1 ≠ 0 ∨ U.symm v 2 ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  have : U.symm v = 0 := by ext k; fin_cases k <;> simp [hn]
  simpa using this

end YuOh
