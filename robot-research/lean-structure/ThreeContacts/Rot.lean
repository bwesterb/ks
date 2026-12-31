import ThreeContacts.LooseBase

/-! Rotation matrices over a field: cofactors, cross products, axes. -/

open Matrix

namespace ThreeContacts

section
variable {K : Type*} [Field K]

/-- Rotation matrices over a field. -/
def Rot (K : Type*) [Field K] : Set (Matrix (Fin 3) (Fin 3) K) := {R | R * Rᵀ = 1 ∧ R.det = 1}

variable {R S : Matrix (Fin 3) (Fin 3) K}

theorem mv (R : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) (i : Fin 3) :
    (R *ᵥ v) i = R i 0 * v 0 + R i 1 * v 1 + R i 2 * v 2 := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

theorem rot_left (h : R ∈ Rot K) : Rᵀ * R = 1 := mul_eq_one_comm.1 h.1

theorem rot_transpose (h : R ∈ Rot K) : Rᵀ ∈ Rot K :=
  ⟨by rw [transpose_transpose]; exact rot_left h, by rw [det_transpose]; exact h.2⟩

theorem rot_mul (h : R ∈ Rot K) (h' : S ∈ Rot K) : R * S ∈ Rot K := by
  refine ⟨?_, by rw [det_mul, h.2, h'.2, one_mul]⟩
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S, h'.1, Matrix.one_mul, h.1]

theorem rot_dot (h : R ∈ Rot K) (v w : Fin 3 → K) : (R *ᵥ v) ⬝ᵥ (R *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_mulVec, rot_left h, vecMul_one]

theorem adj (h : R ∈ Rot K) : R.adjugate = Rᵀ := by
  calc R.adjugate = R.adjugate * (R * Rᵀ) := by rw [h.1, Matrix.mul_one]
    _ = Rᵀ := by rw [← Matrix.mul_assoc, adjugate_mul, h.2, one_smul, Matrix.one_mul]

/-- The entries of a rotation are its cofactors. -/
theorem cof (h : R ∈ Rot K) :
    (R 0 0 = R 1 1 * R 2 2 - R 1 2 * R 2 1 ∧ R 0 1 = R 1 2 * R 2 0 - R 1 0 * R 2 2 ∧
      R 0 2 = R 1 0 * R 2 1 - R 1 1 * R 2 0) ∧
    (R 1 0 = R 0 2 * R 2 1 - R 0 1 * R 2 2 ∧ R 1 1 = R 0 0 * R 2 2 - R 0 2 * R 2 0 ∧
      R 1 2 = R 0 1 * R 2 0 - R 0 0 * R 2 1) ∧
    (R 2 0 = R 0 1 * R 1 2 - R 0 2 * R 1 1 ∧ R 2 1 = R 0 2 * R 1 0 - R 0 0 * R 1 2 ∧
      R 2 2 = R 0 0 * R 1 1 - R 0 1 * R 1 0) := by
  have e := adj h
  have E : ∀ i j, R j i = R.adjugate i j := fun i j => by rw [e]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rw [E] <;>
    simp [adjugate_fin_three] <;> ring

theorem rot_cross (h : R ∈ Rot K) (v w : Fin 3 → K) :
    R *ᵥ (v ⨯₃ w) = (R *ᵥ v) ⨯₃ (R *ᵥ w) := by
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, g, i, j⟩ := cof h
  refine ext3 ?_ ?_ ?_ <;> simp only [cross_apply, mv, cons_val]
  · linear_combination (v 1 * w 2 - v 2 * w 1) * a + (v 2 * w 0 - v 0 * w 2) * b +
      (v 0 * w 1 - v 1 * w 0) * c
  · linear_combination (v 1 * w 2 - v 2 * w 1) * d + (v 2 * w 0 - v 0 * w 2) * e +
      (v 0 * w 1 - v 1 * w 0) * f
  · linear_combination (v 1 * w 2 - v 2 * w 1) * g + (v 2 * w 0 - v 0 * w 2) * i +
      (v 0 * w 1 - v 1 * w 0) * j

/-- A rotation is known from the images of two vectors. -/
theorem rot_ext (hR : R ∈ Rot K) (hS : S ∈ Rot K) {v w : Fin 3 → K}
    (h : (v ⨯₃ w) ⬝ᵥ (v ⨯₃ w) ≠ 0) (hv : R *ᵥ v = S *ᵥ v) (hw : R *ᵥ w = S *ᵥ w) : R = S := by
  have hc : R *ᵥ (v ⨯₃ w) = S *ᵥ (v ⨯₃ w) := by rw [rot_cross hR, rot_cross hS, hv, hw]
  set M : Matrix (Fin 3) (Fin 3) K := (of ![v, w, v ⨯₃ w])ᵀ with hM
  have hdet : M.det ≠ 0 := by
    rw [hM, det_transpose]
    intro e; apply h; rw [← e, det_fin_three, dot3]
    simp [cross_apply]; ring
  have : R * M = S * M := by
    ext i j
    have col : ∀ T : Matrix (Fin 3) (Fin 3) K, (T * M) i j = (T *ᵥ (![v, w, v ⨯₃ w] j)) i :=
      fun T => by simp [mul_apply, mulVec, dotProduct, hM]
    rw [col, col]
    fin_cases j
    · exact congrFun hv i
    · exact congrFun hw i
    · exact congrFun hc i
  have u : IsUnit M.det := hdet.isUnit
  calc R = R * M * M⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]
    _ = S := by rw [this, Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]

end

/-- Axes for two vectors that are not parallel: the first on the third axis, the second in the plane
of the first and third. -/
theorem exists_axes {v w : Fin 3 → ℝ} (h : v ⨯₃ w ≠ 0) : ∃ P ∈ Rot ℝ, ∃ α x z : ℝ, α ≠ 0 ∧ x ≠ 0 ∧
    P *ᵥ v = ![0, 0, α] ∧ P *ᵥ w = ![x, 0, z] := by
  have v0 : v ≠ 0 := by rintro rfl; simp at h
  have pos : ∀ {t : Fin 3 → ℝ}, t ≠ 0 → 0 < t ⬝ᵥ t := fun {t} ht =>
    lt_of_le_of_ne (by rw [dot3]; nlinarith [sq_nonneg (t 0), sq_nonneg (t 1), sq_nonneg (t 2)])
      (self_ne ht).symm
  set n := v ⨯₃ w with hn
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, m ≠ 0 ∧ m ^ 2 * (v ⬝ᵥ v) = 1 :=
    ⟨(√(v ⬝ᵥ v))⁻¹, by have := pos v0; positivity, by
      rw [inv_pow, Real.sq_sqrt (pos v0).le, inv_mul_cancel₀ (self_ne v0)]⟩
  obtain ⟨k, k0, hk⟩ : ∃ k : ℝ, k ≠ 0 ∧ k ^ 2 * (n ⬝ᵥ n) = 1 :=
    ⟨(√(n ⬝ᵥ n))⁻¹, by have := pos h; positivity, by
      rw [inv_pow, Real.sq_sqrt (pos h).le, inv_mul_cancel₀ (self_ne h)]⟩
  have nv : n ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact dot_self_cross _ _
  have nw : n ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact dot_cross_self _ _
  set p := (k • n) ⨯₃ (m • v) with hp
  have l : ∀ s t : Fin 3 → ℝ, (s ⨯₃ t) ⬝ᵥ (s ⨯₃ t) = (s ⬝ᵥ s) * (t ⬝ᵥ t) - (s ⬝ᵥ t) ^ 2 := fun s t => by
    simp only [dot3, cross_apply, cons_val]; ring
  have knn : (k • n) ⬝ᵥ (k • n) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; linear_combination hk
  have mvv : (m • v) ⬝ᵥ (m • v) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; linear_combination hm
  have nmv : (k • n) ⬝ᵥ (m • v) = 0 := by rw [smul_dotProduct, dotProduct_smul, nv]; simp
  have pp : p ⬝ᵥ p = 1 := by rw [hp, l, knn, mvv, nmv]; norm_num
  have pn : (k • n) ⬝ᵥ p = 0 := dot_self_cross _ _
  have pv : (m • v) ⬝ᵥ p = 0 := dot_cross_self _ _
  have row : ∀ t : Fin 3 → ℝ, (of ![p, k • n, m • v]) *ᵥ t = ![p ⬝ᵥ t, (k • n) ⬝ᵥ t, (m • v) ⬝ᵥ t] :=
    fun t => by funext i; fin_cases i <;> rfl
  refine ⟨of ![p, k • n, m • v], ⟨?_, ?_⟩, m * (v ⬝ᵥ v), p ⬝ᵥ w, (m • v) ⬝ᵥ w,
    mul_ne_zero m0 (self_ne v0), ?_, ?_, ?_⟩
  · ext i j
    have : (of ![p, k • n, m • v] * (of ![p, k • n, m • v])ᵀ) i j =
        (![p, k • n, m • v] i) ⬝ᵥ (![p, k • n, m • v] j) := rfl
    rw [this]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val]
    · exact pp
    · rw [dotProduct_comm]; exact pn
    · rw [dotProduct_comm]; exact pv
    · exact pn
    · exact knn
    · exact nmv
    · exact pv
    · rw [dotProduct_comm]; exact nmv
    · exact mvv
  · rw [show (of ![p, k • n, m • v]) = ![p, k • n, m • v] from rfl, ← triple_product_eq_det]
    exact pp
  · have e : p ⬝ᵥ w = k * m * (n ⬝ᵥ n) := by
      rw [hp]; simp only [hn, dot3, cross_apply, cons_val, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero k0 m0) (self_ne h)
  · rw [row]
    have e1 : p ⬝ᵥ v = 0 := by
      have := pv; rw [smul_dotProduct, smul_eq_mul] at this
      rw [dotProduct_comm]; exact (mul_eq_zero.1 this).resolve_left m0
    rw [e1, smul_dotProduct, smul_dotProduct, nv]; simp
  · rw [row, smul_dotProduct (v := n), nw]; simp

end ThreeContacts
