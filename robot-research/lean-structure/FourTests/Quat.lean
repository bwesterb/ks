import FourTests.Statement

/-! Rotations from quaternions `(x, y, z, w)`, scalar last. -/

open Matrix

namespace FourTests

/-- The rotation of a quaternion, times the square of its length. -/
def rot (q : Fin 4 → ℝ) : M3 :=
  !![q 3 ^ 2 + q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2, 2 * (q 0 * q 1 - q 3 * q 2), 2 * (q 0 * q 2 + q 3 * q 1);
     2 * (q 0 * q 1 + q 3 * q 2), q 3 ^ 2 - q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2, 2 * (q 1 * q 2 - q 3 * q 0);
     2 * (q 0 * q 2 - q 3 * q 1), 2 * (q 1 * q 2 + q 3 * q 0), q 3 ^ 2 - q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2]

/-- The square of the length. -/
def len (q : Fin 4 → ℝ) : ℝ := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

theorem rot_mem {q : Fin 4 → ℝ} (h : len q = 1) : rot q ∈ SO3 := by
  have k : (rot q)ᵀ * rot q = (len q ^ 2) • (1 : M3) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot, len, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have d : (rot q).det = len q ^ 3 := by simp [rot, len, Matrix.det_fin_three]; ring
  exact ⟨by rw [k, h]; simp, by rw [d, h]; norm_num⟩

theorem rot_smul (s : ℝ) (q : Fin 4 → ℝ) : rot (s • q) = s ^ 2 • rot q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot] <;> ring

theorem len_smul (s : ℝ) (q : Fin 4 → ℝ) : len (s • q) = s ^ 2 * len q := by simp [len]; ring

theorem len_pos {q : Fin 4 → ℝ} (h : q ≠ 0) : 0 < len q := by
  by_contra hn
  apply h
  have : len q = 0 := le_antisymm (not_lt.1 hn) (by unfold len; positivity)
  unfold len at this
  funext i
  have h0 := sq_nonneg (q 0); have h1 := sq_nonneg (q 1); have h2 := sq_nonneg (q 2); have h3 := sq_nonneg (q 3)
  fin_cases i <;> simp <;> apply pow_eq_zero_iff two_ne_zero |>.1 <;> linarith

/-- The normalised rotation. -/
theorem rot_div {q : Fin 4 → ℝ} (h : q ≠ 0) : (len q)⁻¹ • rot q ∈ SO3 := by
  have hp := len_pos h
  have e : (len q)⁻¹ • rot q = rot ((√(len q))⁻¹ • q) := by rw [rot_smul, inv_pow, Real.sq_sqrt hp.le]
  rw [e]
  exact rot_mem (by rw [len_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne'])

/-- A rotation equals its cofactor matrix. -/
theorem cofactor {R : M3} (h : R ∈ SO3) : ∀ i j, R i j = R.adjugate j i := by
  have : R.adjugate = Rᵀ := by
    have h1 : R * R.adjugate = 1 := by rw [Matrix.mul_adjugate, h.2, one_smul]
    calc R.adjugate = (Rᵀ * R) * R.adjugate := by rw [h.1, one_mul]
      _ = Rᵀ := by rw [Matrix.mul_assoc, h1, mul_one]
  intro i j; rw [this]; rfl

set_option maxHeartbeats 4000000 in
/-- **Every rotation comes from a unit quaternion.** -/
theorem exists_quat {R : M3} (h : R ∈ SO3) : ∃ q : Fin 4 → ℝ, len q = 1 ∧ R = rot q := by
  have C := cofactor h
  have c00 := C 0 0; have c01 := C 0 1; have c02 := C 0 2; have c10 := C 1 0; have c11 := C 1 1; have c12 := C 1 2; have c20 := C 2 0; have c21 := C 2 1; have c22 := C 2 2
  have O : ∀ i j, ∑ k, R k i * R k j = (1 : M3) i j := fun i j => by rw [← h.1]; rfl
  have o00 := O 0 0; have o01 := O 0 1; have o02 := O 0 2; have o11 := O 1 1; have o12 := O 1 2; have o22 := O 2 2
  simp [Matrix.adjugate_fin_three, Fin.sum_univ_three] at c00 c01 c02 c10 c11 c12 c20 c21 c22 o00 o01 o02 o11 o12 o22
  suffices ∃ (q : Fin 4 → ℝ) (s : ℝ), 0 < s ∧ len q = s ∧ rot q = s • R by
    obtain ⟨q, s, hs, h1, h2⟩ := this
    refine ⟨(√s)⁻¹ • q, by rw [len_smul, inv_pow, Real.sq_sqrt hs.le, h1, inv_mul_cancel₀ hs.ne'], ?_⟩
    rw [rot_smul, inv_pow, Real.sq_sqrt hs.le, h2, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have h' : Rᵀ ∈ SO3 := by
    refine ⟨?_, by rw [Matrix.det_transpose]; exact h.2⟩
    rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 h.1
  have P : ∀ i j, ∑ k, R i k * R j k = (1 : M3) i j := fun i j => by rw [← h'.1]; rfl
  have p00 := P 0 0; have p01 := P 0 1; have p02 := P 0 2; have p11 := P 1 1; have p12 := P 1 2; have p22 := P 2 2
  simp [Fin.sum_univ_three] at p00 p01 p02 p11 p12 p22
  have e : ∀ (q : Fin 4 → ℝ) (s : ℝ), (∀ i j, rot q i j = s * R i j) → rot q = s • R := fun q s h => by ext i j; simpa using h i j
  clear C O P h h'
  by_cases h3 : 0 < 1 + R 0 0 + R 1 1 + R 2 2
  · refine ⟨![R 2 1 - R 1 2, R 0 2 - R 2 0, R 1 0 - R 0 1, 1 + R 0 0 + R 1 1 + R 2 2], 4 * (1 + R 0 0 + R 1 1 + R 2 2), by linarith, ?_, e _ _ ?_⟩
    · simp [len]; linarith
    · intro i j; fin_cases i <;> fin_cases j <;> simp [rot] <;> linarith
  by_cases h0 : 0 < 1 + R 0 0 - R 1 1 - R 2 2
  · refine ⟨![1 + R 0 0 - R 1 1 - R 2 2, R 0 1 + R 1 0, R 0 2 + R 2 0, R 2 1 - R 1 2], 4 * (1 + R 0 0 - R 1 1 - R 2 2), by linarith, ?_, e _ _ ?_⟩
    · simp [len]; linarith
    · intro i j; fin_cases i <;> fin_cases j <;> simp [rot] <;> linarith
  by_cases h1 : 0 < 1 - R 0 0 + R 1 1 - R 2 2
  · refine ⟨![R 0 1 + R 1 0, 1 - R 0 0 + R 1 1 - R 2 2, R 1 2 + R 2 1, R 0 2 - R 2 0], 4 * (1 - R 0 0 + R 1 1 - R 2 2), by linarith, ?_, e _ _ ?_⟩
    · simp [len]; linarith
    · intro i j; fin_cases i <;> fin_cases j <;> simp [rot] <;> linarith
  · have h2 : 0 < 1 - R 0 0 - R 1 1 + R 2 2 := by linarith
    refine ⟨![R 0 2 + R 2 0, R 1 2 + R 2 1, 1 - R 0 0 - R 1 1 + R 2 2, R 1 0 - R 0 1], 4 * (1 - R 0 0 - R 1 1 + R 2 2), by linarith, ?_, e _ _ ?_⟩
    · simp [len]; linarith
    · intro i j; fin_cases i <;> fin_cases j <;> simp [rot] <;> linarith

/-! ### The group and the averages -/

theorem one_mem : (1 : M3) ∈ SO3 := ⟨by simp, by simp⟩

theorem mul_mem {P R : M3} (hP : P ∈ SO3) (hR : R ∈ SO3) : P * R ∈ SO3 :=
  ⟨by rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hP.1, Matrix.one_mul, hR.1], by rw [det_mul, hP.2, hR.2, one_mul]⟩

theorem transpose_mem {R : M3} (h : R ∈ SO3) : Rᵀ ∈ SO3 :=
  ⟨by rw [transpose_transpose]; exact mul_eq_one_comm.1 h.1, by rw [det_transpose]; exact h.2⟩

/-- A closed-under-averages property that holds for the frames holds for their averages. -/
theorem averages_ind {A : Set M3} (hA : Convex ℝ A) (h : SO3 ⊆ A) : Averages ⊆ A := convexHull_min h hA

theorem mul_average {P W : M3} (hP : P ∈ SO3) (hW : W ∈ Averages) : P * W ∈ Averages := by
  have : Convex ℝ {U : M3 | P * U ∈ Averages} := by
    intro U hU V hV a b ha hb hab
    show P * (a • U + b • V) ∈ Averages
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    exact convex_convexHull ℝ _ hU hV ha hb hab
  exact averages_ind this (fun R hR => subset_convexHull ℝ _ (mul_mem hP hR)) hW

theorem average_mul {P W : M3} (hP : P ∈ SO3) (hW : W ∈ Averages) : W * P ∈ Averages := by
  have : Convex ℝ {U : M3 | U * P ∈ Averages} := by
    intro U hU V hV a b ha hb hab
    show (a • U + b • V) * P ∈ Averages
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    exact convex_convexHull ℝ _ hU hV ha hb hab
  exact averages_ind this (fun R hR => subset_convexHull ℝ _ (mul_mem hR hP)) hW

/-- An average of frames does not lengthen a vector. -/
theorem contraction {W : M3} (hW : W ∈ Averages) (y : Fin 3 → ℝ) : (W *ᵥ y) ⬝ᵥ (W *ᵥ y) ≤ y ⬝ᵥ y := by
  have : Convex ℝ {U : M3 | (U *ᵥ y) ⬝ᵥ (U *ᵥ y) ≤ y ⬝ᵥ y} := by
    intro U hU V hV a b ha hb hab
    simp only [Set.mem_setOf_eq] at *
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    generalize U *ᵥ y = u at *; generalize V *ᵥ y = v at *; generalize y ⬝ᵥ y = r at *
    have hs : 0 ≤ (u - v) ⬝ᵥ (u - v) := by simp only [dotProduct, Fin.sum_univ_three]; nlinarith [mul_self_nonneg ((u - v) 0), mul_self_nonneg ((u - v) 1), mul_self_nonneg ((u - v) 2)]
    have e : (a • u + b • v) ⬝ᵥ (a • u + b • v) = a * (u ⬝ᵥ u) + b * (v ⬝ᵥ v) - a * b * ((u - v) ⬝ᵥ (u - v)) := by
      obtain rfl : b = 1 - a := by linarith
      simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h1 := mul_le_mul_of_nonneg_left hU ha; have h2 := mul_le_mul_of_nonneg_left hV hb
    have h3 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    have := mul_nonneg (mul_nonneg ha hb) hs
    linarith
  refine averages_ind this (fun R hR => ?_) hW
  show (R *ᵥ y) ⬝ᵥ (R *ᵥ y) ≤ y ⬝ᵥ y
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hR.1, Matrix.vecMul_one]

/-- **A frame with a given unit vector as column `i`** (a half turn does it). -/
theorem exists_col (i : Fin 3) {y : Fin 3 → ℝ} (h : y ⬝ᵥ y = 1) : ∃ R ∈ SO3, R.col i = y := by
  by_cases hy : 1 + y i = 0
  · have hi : y i = -1 := by linarith
    simp only [dotProduct, Fin.sum_univ_three] at h
    refine ⟨rot ![if i = 1 then 1 else 0, if i = 2 then 1 else 0, if i = 0 then 1 else 0, 0], rot_mem (by fin_cases i <;> simp [len]), ?_⟩
    have z : ∀ k, k ≠ i → y k = 0 := by
      intro k hk; apply mul_self_eq_zero.1
      fin_cases i <;> fin_cases k <;> simp at hk hi ⊢ <;> rw [hi] at h <;> nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2)]
    funext k
    fin_cases i <;> fin_cases k <;> simp [rot, Matrix.col] at hi z ⊢ <;> simp [hi, z]
  · simp only [dotProduct, Fin.sum_univ_three] at h
    have hp : 0 < 2 * (1 + y i) := by
      have : -1 ≤ y i := by fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2)]
      have := lt_of_le_of_ne this (fun e => hy (by linarith)); linarith
    let q : Fin 4 → ℝ := ![y 0 + if i = 0 then 1 else 0, y 1 + if i = 1 then 1 else 0, y 2 + if i = 2 then 1 else 0, 0]
    have hl : len q = 2 * (1 + y i) := by fin_cases i <;> simp [q, len] <;> linarith
    have hq : q ≠ 0 := by intro e; rw [e] at hl; simp [len] at hl; exact hy hl
    refine ⟨_, rot_div hq, ?_⟩
    rw [hl]
    have hne := hp.ne'
    funext k
    show (2 * (1 + y i))⁻¹ * rot q k i = y k
    rw [inv_mul_eq_iff_eq_mul₀ hne]
    fin_cases i <;> fin_cases k <;> simp [q, rot] <;> linarith

end FourTests
