import Fields.Statement

/-! # Bilinear algebra in `K³` and the colouring by a quadratic character -/

open scoped Matrix

namespace Fields

variable {K : Type*} [Field K] {M : Matrix (Fin 3) (Fin 3) K}

theorem bil_add_left (u u' v : Fin 3 → K) : bil M (u + u') v = bil M u v + bil M u' v := by
  simp [bil, add_dotProduct]
theorem bil_add_right (u v v' : Fin 3 → K) : bil M u (v + v') = bil M u v + bil M u v' := by
  simp [bil, Matrix.mulVec_add, dotProduct_add]
theorem bil_smul_left (r : K) (u v : Fin 3 → K) : bil M (r • u) v = r * bil M u v := by
  simp [bil, smul_dotProduct]
theorem bil_smul_right (r : K) (u v : Fin 3 → K) : bil M u (r • v) = r * bil M u v := by
  simp [bil, Matrix.mulVec_smul, dotProduct_smul]
@[simp] theorem bil_zero_left (v : Fin 3 → K) : bil M 0 v = 0 := by simp [bil]
@[simp] theorem bil_zero_right (v : Fin 3 → K) : bil M v 0 = 0 := by simp [bil]

theorem bil_comm (hM : M.IsSymm) (u v : Fin 3 → K) : bil M u v = bil M v u := by
  unfold bil
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

theorem bil_smul_matrix (r : K) (u v : Fin 3 → K) : bil (r • M) u v = r * bil M u v := by
  simp [bil, Matrix.smul_mulVec, dotProduct_smul]

theorem bil_map {L : Type*} [Field L] (φ : K →+* L) (u v : Fin 3 → K) :
    bil (M.map φ) (φ ∘ u) (φ ∘ v) = φ (bil M u v) := by
  simp [bil, dotProduct, Matrix.mulVec, Fin.sum_univ_three]

/-- The matrix with rows `u, v, w`. -/
def rows (u v w : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K := Matrix.of ![u, v, w]

theorem gram_eq (u v w : Fin 3 → K) : rows u v w * M * (rows u v w)ᵀ =
    !![bil M u u, bil M u v, bil M u w; bil M v u, bil M v v, bil M v w;
      bil M w u, bil M w v, bil M w w] := by
  ext i j
  rw [Matrix.mul_assoc]
  fin_cases i <;> fin_cases j <;>
    simp [rows, bil, Matrix.mul_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three]

theorem gram_det (u v w : Fin 3 → K) :
    (!![bil M u u, bil M u v, bil M u w; bil M v u, bil M v v, bil M v w;
      bil M w u, bil M w v, bil M w w]).det = M.det * (rows u v w).det ^ 2 := by
  rw [← gram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- For an orthogonal base the product of the three values is the discriminant times a square. -/
theorem base_det (hM : M.IsSymm) {u v w : Fin 3 → K} (h1 : bil M u v = 0) (h2 : bil M u w = 0)
    (h3 : bil M v w = 0) :
    bil M u u * bil M v v * bil M w w = M.det * (rows u v w).det ^ 2 := by
  rw [← gram_det, Matrix.det_fin_three]
  simp [h1, h2, h3, bil_comm hM v u, bil_comm hM w u, bil_comm hM w v]

/-- Two orthogonal vectors (any two) have a common nonzero orthogonal vector. -/
theorem third (u v : Fin 3 → K) : ∃ w : Fin 3 → K, w ≠ 0 ∧ bil M u w = 0 ∧ bil M v w = 0 := by
  have h : (rows (u ᵥ* M) (v ᵥ* M) 0).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 2 (by intro j; simp [rows])
  obtain ⟨w, hw, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨w, hw, ?_, ?_⟩
  · have := congrFun h1 0
    simpa [bil, Matrix.mulVec, rows, Matrix.dotProduct_mulVec] using this
  · have := congrFun h1 1
    simpa [bil, Matrix.mulVec, rows, Matrix.dotProduct_mulVec] using this

theorem chi_sq (χ : K →*₀ ℤ) {x : K} (hx : x ≠ 0) : χ x = 1 ∨ χ x = -1 := by
  have h : χ x * χ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h)

theorem Anisotropic.ne {M : Matrix (Fin 3) (Fin 3) K} (h : Anisotropic M) {v : Fin 3 → K}
    (hv : v ≠ 0) : bil M v v ≠ 0 := fun h0 => hv (h v h0)

/-- **Colouring by a quadratic character.**  `K` any field, `M` an anisotropic ternary form over
`K`, `χ` a character of `Kˣ` with values `±1`.  If no orthogonal base has `χ (det M * q) = 1` at all
three rays, then `χ (det M * q(v)) = 1` is a 010-colouring of all rays of `K³`. -/
theorem character_colouring (hM : M.IsSymm) (ha : Anisotropic M) (χ : K →*₀ ℤ)
    (h : ¬∃ u v w, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ bil M u v = 0 ∧ bil M u w = 0 ∧ bil M v w = 0 ∧
      χ (M.det * bil M u u) = 1 ∧ χ (M.det * bil M v v) = 1 ∧ χ (M.det * bil M w w) = 1) :
    IsColouring M {v | χ (M.det * bil M v v) = 1} := by
  -- in a base the product of the three signs is 1
  have key : ∀ u v w, u ≠ 0 → v ≠ 0 → w ≠ 0 → bil M u v = 0 → bil M u w = 0 → bil M v w = 0 →
      χ (M.det * bil M u u) * χ (M.det * bil M v v) * χ (M.det * bil M w w) = 1 := by
    intro u v w hu hv hw h1 h2 h3
    have e := base_det hM h1 h2 h3
    have hne : M.det * (rows u v w).det ^ 2 ≠ 0 :=
      e ▸ mul_ne_zero (mul_ne_zero (ha.ne hu) (ha.ne hv)) (ha.ne hw)
    have hd : M.det ≠ 0 := left_ne_zero_of_mul hne
    have hr : (rows u v w).det ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have e2 : M.det * bil M u u * (M.det * bil M v v) * (M.det * bil M w w)
        = (M.det ^ 2 * (rows u v w).det) * (M.det ^ 2 * (rows u v w).det) := by
      linear_combination M.det ^ 3 * e
    rw [← map_mul, ← map_mul, e2, map_mul]
    rcases chi_sq χ (mul_ne_zero (pow_ne_zero 2 hd) hr) with h | h <;> rw [h] <;> rfl
  have dn : ∀ u v w, u ≠ 0 → v ≠ 0 → w ≠ 0 → bil M u v = 0 → bil M u w = 0 → bil M v w = 0 →
      M.det ≠ 0 := by
    intro u v w hu hv hw h1 h2 h3 h0
    have e := base_det hM h1 h2 h3
    rw [h0, zero_mul] at e
    exact mul_ne_zero (mul_ne_zero (ha.ne hu) (ha.ne hv)) (ha.ne hw) e
  refine ⟨?_, ?_, ?_⟩
  · intro r hr v
    have : M.det * bil M (r • v) (r • v) = (r * r) * (M.det * bil M v v) := by
      rw [bil_smul_left, bil_smul_right]; ring
    simp only [Set.mem_ofPred_eq]
    rw [this, map_mul χ (r * r), map_mul χ r r]
    rcases chi_sq χ hr with h | h <;> rw [h] <;> simp
  · rintro u v hu hv huv ⟨h1, h2⟩
    obtain ⟨w, hw, h3, h4⟩ := third (M := M) u v
    have := key u v w hu hv hw huv h3 h4
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1, h2, one_mul, one_mul] at this
    exact h ⟨u, v, w, hu, hv, hw, huv, h3, h4, h1, h2, this⟩
  · intro u v w hu hv hw h1 h2 h3
    have hk := key u v w hu hv hw h1 h2 h3
    have hd := dn u v w hu hv hw h1 h2 h3
    simp only [Set.mem_ofPred_eq]
    rcases chi_sq χ (mul_ne_zero hd (ha.ne hu)) with a | a
    · exact Or.inl a
    rcases chi_sq χ (mul_ne_zero hd (ha.ne hv)) with b | b
    · exact Or.inr (Or.inl b)
    rcases chi_sq χ (mul_ne_zero hd (ha.ne hw)) with c | c
    · exact Or.inr (Or.inr c)
    rw [a, b, c] at hk; norm_num at hk

end Fields
