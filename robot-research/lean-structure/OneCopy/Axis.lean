import OneCopy.Facts

/-! # Three matched bodies force a coincidence (049zze, section 1): the axis of a rotation -/

open TriangleRules BowTies BalancedCuts
open scoped InnerProductSpace

namespace OneCopy

/-- A rotation matrix with rows `(a,b,c)`, `(d,e,f)`, `(g,h,i)` that takes the three body vectors `(1,1,1)`, `(-1,1,1)`, `(1,-1,1)` to vectors perpendicular to themselves fixes the first, the second or the
third axis, or the fourth body `(1,1,-1)`. -/
theorem axis {a b c d e f g h i : ℝ} (r1 : a * a + b * b + c * c = 1) (r2 : d * d + e * e + f * f = 1) (r3 : g * g + h * h + i * i = 1)
    (s1 : a * a + d * d + g * g = 1) (s2 : b * b + e * e + h * h = 1) (s3 : c * c + f * f + i * i = 1) (r12 : a * d + b * e + c * f = 0) (r13 : a * g + b * h + c * i = 0) (r23 : d * g + e * h + f * i = 0)
    (s12 : a * b + d * e + g * h = 0) (s13 : a * c + d * f + g * i = 0) (s23 : b * c + e * f + h * i = 0)
    (ca : a = e * i - f * h) (cb : b = f * g - d * i) (cc : c = d * h - e * g) (cd : d = c * h - b * i) (ce : e = a * i - c * g) (cf : f = b * g - a * h) (cg : g = b * f - c * e) (ch : h = c * d - a * f) (ci : i = a * e - b * d)
    (h1 : a + b + c + (d + e + f) + (g + h + i) = 0) (h2 : a - b - c + (-d + e + f) + (-g + h + i) = 0) (h3 : a - b + c + (-d + e - f) + (g - h + i) = 0) :
    (a = 1 ∧ d = 0 ∧ g = 0) ∨ (b = 0 ∧ e = 1 ∧ h = 0) ∨ (c = 0 ∧ f = 0 ∧ i = 1) ∨ (a + b - c = 1 ∧ d + e - f = 1 ∧ g + h - i = -1) := by
  have q1 : f + h = -(a + e + i) := by linarith
  have q2 : c + g = -(a + e + i) := by linarith
  have q3 : b + d = a + e + i := by linarith
  have m12 : (1 + a - e - i) * (1 - a + e - i) = (b + d) * (b + d) := by linear_combination -2 * ci - r1 - r2 + s3
  have m13 : (1 + a - e - i) * (1 - a - e + i) = (c + g) * (c + g) := by linear_combination -2 * ce - r1 - r3 + s2
  have m23 : (1 - a + e - i) * (1 - a - e + i) = (f + h) * (f + h) := by linear_combination -2 * ca - r2 - r3 + s1
  have n1 : (b + d) * (c + g) = (1 + a - e - i) * (f + h) := by linear_combination s23 + r23 - cf - ch
  have n2 : (b + d) * (f + h) = (1 - a + e - i) * (c + g) := by linear_combination s13 + r13 - cc - cg
  have n3 : (c + g) * (f + h) = (1 - a - e + i) * (b + d) := by linear_combination s12 + r12 - cb - cd
  -- the fixed vectors are the columns of `t + tᵀ + (1 - τ)`
  have u11 : a * (1 + a - e - i) + b * (b + d) + c * (c + g) = 1 + a - e - i := by linear_combination r1 + ce + ci
  have u21 : d * (1 + a - e - i) + e * (b + d) + f * (c + g) = b + d := by linear_combination r12 - cb
  have u31 : g * (1 + a - e - i) + h * (b + d) + i * (c + g) = c + g := by linear_combination r13 - cc
  have u12 : a * (b + d) + b * (1 - a + e - i) + c * (f + h) = b + d := by linear_combination r12 - cd
  have u22 : d * (b + d) + e * (1 - a + e - i) + f * (f + h) = 1 - a + e - i := by linear_combination r2 + ca + ci
  have u32 : g * (b + d) + h * (1 - a + e - i) + i * (f + h) = f + h := by linear_combination r23 - cf
  have u13 : a * (c + g) + b * (f + h) + c * (1 - a - e + i) = c + g := by linear_combination r13 - cg
  have u23 : d * (c + g) + e * (f + h) + f * (1 - a - e + i) = f + h := by linear_combination r23 - ch
  have u33 : g * (c + g) + h * (f + h) + i * (1 - a - e + i) = 1 - a - e + i := by linear_combination r3 + ca + ce
  by_cases k : a + e + i = 0
  · rw [q1, k] at m23 n1 n2 n3 u12 u22 u32 u13 u23 u33
    rw [q2, k] at m13 n1 n2 n3 u11 u21 u31 u13 u23 u33
    rw [q3, k] at m12 n1 n2 n3 u11 u21 u31 u12 u22 u32
    by_cases k1 : 1 + a - e - i = 0
    · by_cases k2 : 1 - a + e - i = 0
      · have k3 : 1 - a - e + i ≠ 0 := by intro k3; linarith
        refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)) <;> apply mul_right_cancel₀ k3 <;> linarith
      · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩) <;> apply mul_right_cancel₀ k2 <;> linarith
    · refine Or.inl ⟨?_, ?_, ?_⟩ <;> apply mul_right_cancel₀ k1 <;> linarith
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [q1, q2, q3] at n1
    have v : 1 + a - e - i = a + e + i := by apply mul_right_cancel₀ k; linarith
    rw [q3, q2, v] at u11 u21 u31
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_right_cancel₀ k <;> linarith

/-- The combination `z` of three vectors. -/
noncomputable def comb (f : Fin 3 → E) (z : ℤ × ℤ × ℤ) : E := (z.1 : ℝ) • f 0 + (z.2.1 : ℝ) • f 1 + (z.2.2 : ℝ) • f 2

/-- The same for two orthonormal frames. -/
theorem axis_frames {f g : Fin 3 → E} (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (h1 : ⟪comb f (1, 1, 1), comb g (1, 1, 1)⟫_ℝ = 0) (h2 : ⟪comb f (-1, 1, 1), comb g (-1, 1, 1)⟫_ℝ = 0)
    (h3 : ⟪comb f (1, -1, 1), comb g (1, -1, 1)⟫_ℝ = 0) : ∃ b ∈ [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, -1)], ∃ s : ℝ, comb g b = s • comb f b := by
  have card : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp
  let F := (basisOfOrthonormalOfCardEqFinrank hf card).toOrthonormalBasis (by simpa using hf)
  let G := (basisOfOrthonormalOfCardEqFinrank hg card).toOrthonormalBasis (by simpa using hg)
  have eF : ∀ i, F i = f i := fun i => by simp [F]
  have eG : ∀ i, G i = g i := fun i => by simp [G]
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ⟪f i, g j⟫_ℝ
  have xg : ∀ v : E, v = ⟪f 0, v⟫_ℝ • f 0 + ⟪f 1, v⟫_ℝ • f 1 + ⟪f 2, v⟫_ℝ • f 2 := fun v => by
    have := F.sum_repr v
    rw [Fin.sum_univ_three] at this
    simpa [F.repr_apply_apply, eF] using this.symm
  have rows : M * M.transpose = 1 := by
    ext i j
    have := G.sum_inner_mul_inner (f i) (f j)
    rw [Matrix.one_apply, ← orthonormal_iff_ite.1 hf i j, ← this, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eG, Matrix.transpose_apply, real_inner_comm (f j) (g k)]
  have cols : M.transpose * M = 1 := mul_eq_one_comm.1 rows
  have key : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M * M.transpose = 1 → M.transpose * M = 1 → M.det = 1 → (∀ z ∈ [((1 : ℤ), (1 : ℤ), (1 : ℤ)), (-1, 1, 1), (1, -1, 1)], z.1 * (z.1 * M 0 0 + z.2.1 * M 0 1 + z.2.2 * M 0 2) +
      z.2.1 * (z.1 * M 1 0 + z.2.1 * M 1 1 + z.2.2 * M 1 2) + z.2.2 * (z.1 * M 2 0 + z.2.1 * M 2 1 + z.2.2 * M 2 2) = 0) →
      ∃ b ∈ [((1 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1), (1, 1, -1)], b.1 * M 0 0 + b.2.1 * M 0 1 + b.2.2 * M 0 2 = b.1 ∧ b.1 * M 1 0 + b.2.1 * M 1 1 + b.2.2 * M 1 2 = b.2.1 ∧
        b.1 * M 2 0 + b.2.1 * M 2 1 + b.2.2 * M 2 2 = b.2.2 := by
    intro M rows cols hd hz
    have adj : M.adjugate = M.transpose := by
      have : M.adjugate * (M * M.transpose) = M.det • M.transpose := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      rwa [rows, Matrix.mul_one, hd, one_smul] at this
    rw [Matrix.adjugate_fin_three] at adj
    have R : ∀ i j, M i 0 * M j 0 + M i 1 * M j 1 + M i 2 * M j 2 = if i = j then 1 else 0 := fun i j => by
      have := congrFun (congrFun rows i) j
      simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this
    have C : ∀ i j, M 0 i * M 0 j + M 1 i * M 1 j + M 2 i * M 2 j = if i = j then 1 else 0 := fun i j => by
      have := congrFun (congrFun cols i) j
      simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this
    have A : ∀ i j, (Matrix.of ![![M 1 1 * M 2 2 - M 1 2 * M 2 1, -(M 0 1 * M 2 2) + M 0 2 * M 2 1, M 0 1 * M 1 2 - M 0 2 * M 1 1],
        ![-(M 1 0 * M 2 2) + M 1 2 * M 2 0, M 0 0 * M 2 2 - M 0 2 * M 2 0, -(M 0 0 * M 1 2) + M 0 2 * M 1 0], ![M 1 0 * M 2 1 - M 1 1 * M 2 0, -(M 0 0 * M 2 1) + M 0 1 * M 2 0, M 0 0 * M 1 1 - M 0 1 * M 1 0]]) i j = M j i :=
      fun i j => congrFun (congrFun adj i) j
    have z1 := hz (1, 1, 1) (by simp)
    have z2 := hz (-1, 1, 1) (by simp)
    have z3 := hz (1, -1, 1) (by simp)
    have a00 := A 0 0; have a01 := A 0 1; have a02 := A 0 2; have a10 := A 1 0; have a11 := A 1 1; have a12 := A 1 2; have a20 := A 2 0; have a21 := A 2 1; have a22 := A 2 2
    simp at a00 a01 a02 a10 a11 a12 a20 a21 a22 z1 z2 z3
    rcases axis (by simpa using R 0 0) (by simpa using R 1 1) (by simpa using R 2 2) (by simpa using C 0 0) (by simpa using C 1 1) (by simpa using C 2 2) (by simpa using R 0 1) (by simpa using R 0 2) (by simpa using R 1 2)
      (by simpa using C 0 1) (by simpa using C 0 2) (by simpa using C 1 2) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
    · exact ⟨(1, 0, 0), by simp, by simp [k1], by simp [k2], by simp [k3]⟩
    · exact ⟨(0, 1, 0), by simp, by simp [k1], by simp [k2], by simp [k3]⟩
    · exact ⟨(0, 0, 1), by simp, by simp [k1], by simp [k2], by simp [k3]⟩
    · exact ⟨(1, 1, -1), by simp, by simp; linarith, by simp; linarith, by simp; linarith⟩
  have ex : ∀ z : ℤ × ℤ × ℤ, ⟪comb f z, comb g z⟫_ℝ = z.1 * (z.1 * M 0 0 + z.2.1 * M 0 1 + z.2.2 * M 0 2) + z.2.1 * (z.1 * M 1 0 + z.2.1 * M 1 1 + z.2.2 * M 1 2) + z.2.2 * (z.1 * M 2 0 + z.2.1 * M 2 1 + z.2.2 * M 2 2) := fun z => by
    simp only [comb, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, M]; ring
  have hz : ∀ z ∈ [((1 : ℤ), (1 : ℤ), (1 : ℤ)), (-1, 1, 1), (1, -1, 1)], ⟪comb f z, comb g z⟫_ℝ = 0 := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have fin : ∀ b : ℤ × ℤ × ℤ, ∀ s : ℝ, b.1 * M 0 0 + b.2.1 * M 0 1 + b.2.2 * M 0 2 = s * b.1 → b.1 * M 1 0 + b.2.1 * M 1 1 + b.2.2 * M 1 2 = s * b.2.1 → b.1 * M 2 0 + b.2.1 * M 2 1 + b.2.2 * M 2 2 = s * b.2.2 → comb g b = s • comb f b := by
    intro b s k0 k1 k2
    have e : ∀ i, ⟪f i, comb g b⟫_ℝ = b.1 * M i 0 + b.2.1 * M i 1 + b.2.2 * M i 2 := fun i => by simp only [comb, inner_add_right, real_inner_smul_right, M]
    rw [xg (comb g b), e, e, e, k0, k1, k2, comb]
    simp only [smul_add, smul_smul]
  have det : M.det = 1 ∨ M.det = -1 := by
    have := congrArg Matrix.det rows
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact mul_self_eq_one_iff.1 this
  rcases det with hd | hd
  · obtain ⟨b, hb, k0, k1, k2⟩ := key M rows cols hd fun z h => by rw [← ex]; exact hz z h
    exact ⟨b, hb, 1, fin b 1 (by rw [k0, one_mul]) (by rw [k1, one_mul]) (by rw [k2, one_mul])⟩
  · obtain ⟨b, hb, k0, k1, k2⟩ := key (-M) (by rw [Matrix.transpose_neg, neg_mul_neg]; exact rows) (by rw [Matrix.transpose_neg, neg_mul_neg]; exact cols) (by rw [Matrix.det_neg, hd]; norm_num) fun z h => by
      have := hz z h
      rw [ex] at this
      simp only [Matrix.neg_apply]; linarith
    simp only [Matrix.neg_apply] at k0 k1 k2
    exact ⟨b, hb, -1, fin b (-1) (by linarith) (by linarith) (by linarith)⟩

/-- The vector with coordinates `z`. -/
theorem vec_whole (U : E ≃ₗᵢ[ℝ] E) (p : Fin 3 → ℤ × ℤ × ℤ) (z w : ℤ × ℤ × ℤ) (k : ℤ) (h1 : z.1 * (p 0).1 + z.2.1 * (p 1).1 + z.2.2 * (p 2).1 = k * w.1) (h2 : z.1 * (p 0).2.1 + z.2.1 * (p 1).2.1 + z.2.2 * (p 2).2.1 = k * w.2.1)
    (h3 : z.1 * (p 0).2.2 + z.2.1 * (p 1).2.2 + z.2.2 * (p 2).2.2 = k * w.2.2) : comb (fun i => U (vec (whole (p i)))) z = (k : ℝ) • U (vec (whole w)) := by
  simp only [comb, ← map_smul, ← map_add]
  congr 1
  ext i; fin_cases i <;> simp [vec, whole, Num.val]
  exacts [by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3]

/-- The 48 signed permutations as frames of whole vectors. -/
def frames : List (List (ℤ × ℤ × ℤ)) :=
  ([(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)] : List (ℤ × ℤ × ℤ)).flatMap fun p => ([(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)] : List (ℤ × ℤ × ℤ)).flatMap fun q =>
    ([(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)] : List (ℤ × ℤ × ℤ)).filterMap fun r => if Interval.dotZ p q = 0 ∧ Interval.dotZ p r = 0 ∧ Interval.dotZ q r = 0 then some [p, q, r] else none

/-- `z` in the frame `p`. -/
def inFrame (p : List (ℤ × ℤ × ℤ)) (z : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (z.1 * (p.getD 0 0).1 + z.2.1 * (p.getD 1 0).1 + z.2.2 * (p.getD 2 0).1, z.1 * (p.getD 0 0).2.1 + z.2.1 * (p.getD 1 0).2.1 + z.2.2 * (p.getD 2 0).2.1, z.1 * (p.getD 0 0).2.2 + z.2.1 * (p.getD 1 0).2.2 + z.2.2 * (p.getD 2 0).2.2)

def neg3 (z : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (-z.1, -z.2.1, -z.2.2)

def bodyZ : List (ℤ × ℤ × ℤ) := [(1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]
def YZ : List (ℤ × ℤ × ℤ) := [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (1, 1, 0), (1, -1, 0)] ++ bodyZ
theorem YV_eq : YV = YZ.map whole := by decide +kernel

instance decZ : DecidableEq (ℤ × ℤ × ℤ) := inferInstance

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 2000 in
/-- **Every permutation of the bodies comes from a signed permutation.** -/
theorem frame_of : ∀ a ∈ bodyZ, ∀ b ∈ bodyZ, ∀ c ∈ bodyZ, a ≠ b → a ≠ c → b ≠ c → ∃ p ∈ frames, (inFrame p (1, 1, 1) = a ∨ inFrame p (1, 1, 1) = neg3 a) ∧ (inFrame p (-1, 1, 1) = b ∨ inFrame p (-1, 1, 1) = neg3 b) ∧
    (inFrame p (1, -1, 1) = c ∨ inFrame p (1, -1, 1) = neg3 c) := by decide +kernel

theorem frames_ok : ∀ p ∈ frames, (Interval.dotZ (p.getD 0 0) (p.getD 0 0) = 1 ∧ Interval.dotZ (p.getD 1 0) (p.getD 1 0) = 1 ∧ Interval.dotZ (p.getD 2 0) (p.getD 2 0) = 1 ∧ Interval.dotZ (p.getD 0 0) (p.getD 1 0) = 0 ∧
    Interval.dotZ (p.getD 0 0) (p.getD 2 0) = 0 ∧ Interval.dotZ (p.getD 1 0) (p.getD 2 0) = 0) ∧ ∀ b ∈ [((1 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1), (1, 1, -1)], ∃ y ∈ YZ, inFrame p b = y ∨ inFrame p b = neg3 y := by decide +kernel

end OneCopy
