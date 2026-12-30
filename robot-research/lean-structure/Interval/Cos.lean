import Interval.Statement

/-! ROW, EDGE, PATH. -/

open scoped InnerProductSpace

namespace Interval

open TriangleRules

section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The unit vector on the line of `v`. -/
noncomputable def hat (v : F) : F := (‖v‖⁻¹ : ℝ) • v

theorem hat_norm {v : F} (h : v ≠ 0) : ‖hat v‖ = 1 := by
  simp [hat, norm_smul, norm_ne_zero_iff.2 h]

theorem hat_orth {v w : F} (h : ⟪v, w⟫_ℝ = 0) : ⟪hat v, hat w⟫_ℝ = 0 := by
  simp [hat, real_inner_smul_left, real_inner_smul_right, h]

theorem csq_hat (v w : F) : csq v w = ⟪hat v, hat w⟫_ℝ ^ 2 := by
  simp only [csq, hat, real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv,
    mul_pow, inv_pow]
  ring

theorem csq_comm (v w : F) : csq v w = csq w v := by
  rw [csq_hat, csq_hat, real_inner_comm]

theorem csq_nonneg (v w : F) : 0 ≤ csq v w := by rw [csq_hat]; positivity

theorem csq_le_one (v w : F) : csq v w ≤ 1 := by
  by_cases hv : v = 0
  · simp [csq, hv]
  by_cases hw : w = 0
  · simp [csq, hw]
  rw [csq_hat, sq_le_one_iff_abs_le_one]
  simpa [hat_norm hv, hat_norm hw] using abs_real_inner_le_norm (hat v) (hat w)

theorem csq_eq_zero {v w : F} (hv : v ≠ 0) (hw : w ≠ 0) : csq v w = 0 ↔ ⟪v, w⟫_ℝ = 0 := by
  simp [csq, hv, hw]

theorem csq_orth {v w : F} (h : ⟪v, w⟫_ℝ = 0) : csq v w = 0 := by simp [csq, h]

theorem csq_unit {v w : F} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : csq v w = ⟪v, w⟫_ℝ ^ 2 := by
  simp [csq, hv, hw]

theorem orthonormal_hat {ι : Type*} {b : ι → F} (h0 : ∀ i, b i ≠ 0)
    (ho : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0) : Orthonormal ℝ fun i => hat (b i) :=
  ⟨fun i => hat_norm (h0 i), fun i j hij => hat_orth (ho i j hij)⟩

theorem edge : Edge := by
  intro F _ _ ι _ v b h0 ho
  by_cases hv : v = 0
  · simp [csq, hv]
  have := (orthonormal_hat h0 ho).sum_inner_products_le (hat v) (s := Finset.univ)
  simp only [csq_hat]
  simpa [hat_norm hv, real_inner_comm] using this

theorem row : Row := by
  intro F _ _ _ ι _ v b hv h0 ho hcard
  have hb := orthonormal_hat h0 ho
  classical
  by_cases hne : Nonempty ι
  · let B0 := basisOfOrthonormalOfCardEqFinrank hb hcard
    have hB0 : Orthonormal ℝ B0 := by
      rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hb
    let B := B0.toOrthonormalBasis hB0
    have hB : ∀ i, B i = hat (b i) := by intro i; simp [B, B0]
    have := B.sum_sq_norm_inner_right (hat v)
    simp only [csq_hat]
    simpa [hB, hat_norm hv, real_inner_comm] using this
  · exfalso
    rw [not_nonempty_iff] at hne
    rw [Fintype.card_eq_zero] at hcard
    have := Module.finrank_zero_iff.1 hcard.symm
    exact hv (Subsingleton.elim _ _)

theorem edge2 {v a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) :
    csq v a + csq v b ≤ 1 := by
  by_cases hv : v = 0
  · simp [csq, hv]
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have := (orthonormal_hat (b := ![a, b]) (by intro i; fin_cases i <;> simp [ha, hb])
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)).sum_inner_products_le
      (hat v) (s := Finset.univ)
  rw [csq_comm v a, csq_comm v b, csq_hat, csq_hat]
  simpa [hat_norm hv, Fin.sum_univ_two] using this

theorem pathLe : PathLe := by
  intro F _ _ p a b q hp ha hb hq pa ab bq
  simp only [csq_hat]
  have np := hat_norm hp; have na := hat_norm ha; have nb := hat_norm hb; have nq := hat_norm hq
  replace pa := hat_orth pa; replace ab := hat_orth ab; replace bq := hat_orth bq
  generalize hat p = p at *; generalize hat a = a at *; generalize hat b = b at *
  generalize hat q = q at *
  have sq1 : ∀ {u : F}, ‖u‖ = 1 → ⟪u, u⟫_ℝ = 1 := fun h => by
    rw [real_inner_self_eq_norm_sq, h, one_pow]
  have e1 : ⟪p - ⟪p, b⟫_ℝ • b, q - ⟪a, q⟫_ℝ • a⟫_ℝ = ⟪p, q⟫_ℝ := by
    have : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      pa, bq, this]
    ring
  have e2 : ⟪p - ⟪p, b⟫_ℝ • b, p - ⟪p, b⟫_ℝ • b⟫_ℝ = 1 - ⟪p, b⟫_ℝ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      sq1 np, sq1 nb, real_inner_comm p b]
    ring
  have e3 : ⟪q - ⟪a, q⟫_ℝ • a, q - ⟪a, q⟫_ℝ • a⟫_ℝ = 1 - ⟪a, q⟫_ℝ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      sq1 na, sq1 nq, real_inner_comm a q]
    ring
  have := real_inner_mul_inner_self_le (p - ⟪p, b⟫_ℝ • b) (q - ⟪a, q⟫_ℝ • a)
  rw [e1, e2, e3] at this
  nlinarith [this]

end

/-- Two orthogonal unit vectors are part of a frame. -/
theorem frame_of {a b : E} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) :
    ∃ c, IsFrame a b c := by
  have ha : a ≠ 0 := by rintro rfl; simp at na
  have hb : b ≠ 0 := by rintro rfl; simp at nb
  have hc : cross a b ≠ 0 := by
    intro h0
    obtain ⟨r, hr⟩ := parallel_of_cross ha h0
    rw [hr, real_inner_smul_right, real_inner_self_eq_norm_sq, na] at ab
    apply hb; rw [hr]; simp at ab; simp [ab]
  exact ⟨hat (cross a b), na, nb, hat_norm hc, ab,
    by simp [hat, real_inner_smul_right, inner_cross_left],
    by simp [hat, real_inner_smul_right, inner_cross_right]⟩

theorem inner_self_one {u : E} (h : ‖u‖ = 1) : ⟪u, u⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, h, one_pow]

theorem pathUnit : PathUnit := by
  intro p a b q np na nb nq pa ab bq
  obtain ⟨c, hf⟩ := frame_of na nb ab
  have h1 := hf.inner p q
  have h2 := hf.inner p p
  have h3 := hf.inner q q
  rw [inner_self_one np] at h2
  rw [inner_self_one nq] at h3
  rw [real_inner_comm] at bq
  rw [pa, bq] at h1
  rw [pa] at h2; rw [bq] at h3
  rw [h1, real_inner_comm q a]
  have e2 : 1 - ⟪p, b⟫_ℝ ^ 2 = ⟪p, c⟫_ℝ ^ 2 := by linear_combination h2
  have e3 : 1 - ⟪q, a⟫_ℝ ^ 2 = ⟪q, c⟫_ℝ ^ 2 := by linear_combination h3
  rw [e2, e3]; ring

theorem path : Path := by
  intro p a b q hp ha hb hq pa ab bq
  simp only [csq_hat]
  exact pathUnit _ _ _ _ (hat_norm hp) (hat_norm ha) (hat_norm hb) (hat_norm hq) (hat_orth pa)
    (hat_orth ab) (hat_orth bq)

/-- ROW for three pairwise orthogonal vectors of `ℝ³`. -/
theorem row3 {v a b c : E} (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) :
    csq v a + csq v b + csq v c = 1 := by
  have hf : IsFrame (hat a) (hat b) (hat c) :=
    ⟨hat_norm ha, hat_norm hb, hat_norm hc, hat_orth ab, hat_orth ac, hat_orth bc⟩
  have := hf.inner (hat v) (hat v)
  rw [inner_self_one (hat_norm hv)] at this
  simp only [csq_hat]
  linear_combination -this

end Interval
