import Balance.Statement

/-! Coordinates, the negative triple, the base on a negative triple, choice of representatives. -/

open scoped InnerProductSpace

namespace Balance

open TriangleRules

theorem inner3 (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- The matrix identity as an identity of inner products. -/
theorem gram_of_sum {ι : Type} [Fintype ι] {v : ι → E} {w : ι → ℝ}
    (h : ∑ i, w i • Matrix.vecMulVec (v i).ofLp (v i).ofLp = 1) (y z : E) :
    ∑ i, w i * ⟪v i, y⟫_ℝ * ⟪v i, z⟫_ℝ = ⟪y, z⟫_ℝ := by
  have e : ∀ a b, ∑ i, w i * (v i a * v i b) = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
    intro a b
    rw [← h, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [Matrix.vecMulVec_apply]
  have h00 := e 0 0
  have h01 := e 0 1
  have h02 := e 0 2
  have h11 := e 1 1
  have h12 := e 1 2
  have h22 := e 2 2
  simp only [Matrix.one_apply_eq] at h00 h11 h22
  rw [Matrix.one_apply_ne (by decide)] at h01 h02 h12
  have k : ∀ i, w i * ⟪v i, y⟫_ℝ * ⟪v i, z⟫_ℝ =
      (y 0 * z 0) * (w i * (v i 0 * v i 0)) + (y 0 * z 1 + y 1 * z 0) * (w i * (v i 0 * v i 1)) +
      (y 0 * z 2 + y 2 * z 0) * (w i * (v i 0 * v i 2)) + (y 1 * z 1) * (w i * (v i 1 * v i 1)) +
      (y 1 * z 2 + y 2 * z 1) * (w i * (v i 1 * v i 2)) + (y 2 * z 2) * (w i * (v i 2 * v i 2)) := by
    intro i; rw [inner3, inner3]; ring
  rw [Finset.sum_congr rfl fun i _ => k i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [inner3]
  simp only [h00, h01, h02, h11, h12, h22]
  ring

theorem exists_orth (u : E) : ∃ y : E, y ≠ 0 ∧ ⟪u, y⟫_ℝ = 0 := by
  by_cases h : u 0 = 0
  · refine ⟨!₂[1, 0, 0], fun e => ?_, ?_⟩
    · have := congrArg (fun z : E => z 0) e; simp at this
    · rw [inner3]; simp [h]
  · refine ⟨!₂[u 1, -u 0, 0], fun e => h ?_, ?_⟩
    · have := congrArg (fun z : E => z 1) e; simpa using this
    · rw [inner3]; simp; ring

/-- **Negative triple**, core, in any real inner product space.  `∑ w (v⬝y)² ≤ y⬝y` for all `y`, and
orthogonal to every `u` there is an eigenvector `y` with eigenvalue 1.  Weights `≥ 0`; on the support the vectors are
nonzero and no two are orthogonal.  (Instead of Perron's theorem: a vector `y` orthogonal to one of
them, and `z` made from the absolute values of the inner products with `y`.) -/
theorem negative_triple_core {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] (v : ι → F) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h0 : ∀ i, w i ≠ 0 → v i ≠ 0)
    (horth : ∀ i j, w i ≠ 0 → w j ≠ 0 → i ≠ j → ⟪v i, v j⟫_ℝ ≠ 0)
    (hle : ∀ y, ∑ i, w i * ⟪v i, y⟫_ℝ ^ 2 ≤ ⟪y, y⟫_ℝ)
    (H : ∀ u : F, ∃ y : F, y ≠ 0 ∧ ⟪u, y⟫_ℝ = 0 ∧
      ∀ z, ∑ i, w i * ⟪v i, y⟫_ℝ * ⟪v i, z⟫_ℝ = ⟪y, z⟫_ℝ) :
    ∃ i j k, w i ≠ 0 ∧ w j ≠ 0 ∧ w k ≠ 0 ∧
      ⟪v i, v j⟫_ℝ * ⟪v i, v k⟫_ℝ * ⟪v j, v k⟫_ℝ < 0 := by
  by_contra hneg
  have hpos : ∀ i j k, w i ≠ 0 → w j ≠ 0 → w k ≠ 0 →
      0 ≤ ⟪v i, v j⟫_ℝ * ⟪v i, v k⟫_ℝ * ⟪v j, v k⟫_ℝ := fun i j k hi hj hk =>
    not_lt.1 fun e => hneg ⟨i, j, k, hi, hj, hk, e⟩
  have hne : ∀ i j, w i ≠ 0 → w j ≠ 0 → ⟪v i, v j⟫_ℝ ≠ 0 := by
    intro i j hi hj
    by_cases e : i = j
    · subst e; exact fun e => h0 i hi (inner_self_eq_zero.1 e)
    · exact horth i j hi hj e
  -- one vector of the support
  obtain ⟨o, ho⟩ : ∃ o, w o ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨y, hy, -, hyz⟩ := H 0
    have := hyz y
    simp only [hall, zero_mul, Finset.sum_const_zero] at this
    exact hy (inner_self_eq_zero.1 this.symm)
  let s : ι → ℝ := fun i => if 0 < ⟪v o, v i⟫_ℝ then 1 else -1
  have hs : ∀ i j, w i ≠ 0 → w j ≠ 0 → 0 < s i * s j * ⟪v i, v j⟫_ℝ := by
    intro i j hi hj
    have h1 := lt_of_le_of_ne (hpos o i j ho hi hj)
      (mul_ne_zero (mul_ne_zero (hne o i ho hi) (hne o j ho hj)) (hne i j hi hj)).symm
    have a1 := hne o i ho hi
    have a2 := hne o j ho hj
    simp only [s]
    split_ifs with p q q
    · have := pos_of_mul_pos_right h1 (mul_pos p q).le; linarith
    · have q' := lt_of_le_of_ne (not_lt.1 q) a2
      have := lt_of_le_of_ne (not_lt.1 (fun e => absurd h1
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p q') e).not_gt)) (hne i j hi hj)
      linarith
    · have p' := lt_of_le_of_ne (not_lt.1 p) a1
      have := lt_of_le_of_ne (not_lt.1 (fun e => absurd h1
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos p' q) e).not_gt)) (hne i j hi hj)
      linarith
    · have p' := lt_of_le_of_ne (not_lt.1 p) a1
      have q' := lt_of_le_of_ne (not_lt.1 q) a2
      have := pos_of_mul_pos_right h1 (mul_pos_of_neg_of_neg p' q').le; linarith
  have hsa : ∀ i, |s i| = 1 := by
    intro i; simp only [s]; split_ifs <;> simp
  have hss : ∀ i, s i * s i = 1 := by
    intro i; simp only [s]; split_ifs <;> simp
  obtain ⟨y, hy0, hoy, hyz⟩ := H (v o)
  let f : ι → ℝ := fun i => |⟪v i, y⟫_ℝ|
  have hf : ∀ i, 0 ≤ f i := fun i => abs_nonneg _
  let z : F := ∑ i, (w i * f i * s i) • v i
  let g : ι → ℝ := fun j => s j * ⟪v j, z⟫_ℝ
  have hg : ∀ j, g j = ∑ i, w i * f i * (s i * s j * ⟪v i, v j⟫_ℝ) := by
    intro j
    simp only [g, z, inner_sum, inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (v i) (v j)]; ring
  have hterm : ∀ j, w j ≠ 0 → ∀ i, 0 ≤ w i * f i * (s i * s j * ⟪v i, v j⟫_ℝ) := by
    intro j hj i
    by_cases hi : w i = 0
    · simp [hi]
    · exact mul_nonneg (mul_nonneg (hw i) (hf i)) (hs i j hi hj).le
  have hfg : ∀ j, w j ≠ 0 → f j ≤ g j := by
    intro j hj
    rw [hg]
    calc f j = |∑ i, w i * ⟪v i, y⟫_ℝ * ⟪v i, v j⟫_ℝ| := by rw [hyz, real_inner_comm]
      _ ≤ ∑ i, |w i * ⟪v i, y⟫_ℝ * ⟪v i, v j⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : w i = 0
        · simp [hi]
        · have e : |⟪v i, v j⟫_ℝ| = s i * s j * ⟪v i, v j⟫_ℝ := by
            rw [← abs_of_pos (hs i j hi hj), abs_mul, abs_mul, hsa, hsa]; ring
          rw [abs_mul, abs_mul, abs_of_nonneg (hw i), e]
  have hfo : f o = 0 := by simp only [f]; rw [hoy, abs_zero]
  have hgo : 0 < g o := by
    rw [hg]
    obtain ⟨i, hi, hfi⟩ : ∃ i, w i ≠ 0 ∧ f i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 := hyz y
      rw [Finset.sum_eq_zero] at h1
      · exact hy0 (inner_self_eq_zero.1 h1.symm)
      · intro i _
        by_cases hi : w i = 0
        · simp [hi]
        · have := abs_eq_zero.1 (hall i hi); simp [this]
    exact Finset.sum_pos' (fun i _ => hterm o ho i) ⟨i, Finset.mem_univ _,
      mul_pos (mul_pos (lt_of_le_of_ne (hw i) hi.symm) (lt_of_le_of_ne (hf i) hfi.symm))
        (hs i o hi ho)⟩
  have e1 : ∑ i, w i * g i * g i ≤ ⟪z, z⟫_ℝ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (hle z)
    simp only [g]
    linear_combination w i * ⟪v i, z⟫_ℝ * ⟪v i, z⟫_ℝ * hss i
  have e2 : ∑ i, w i * f i * g i = ⟪z, z⟫_ℝ := by
    have : ⟪z, z⟫_ℝ = ⟪∑ i, (w i * f i * s i) • v i, z⟫_ℝ := rfl
    rw [this, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]; simp only [g]; ring
  have e3 : 0 < ∑ i, w i * g i * (g i - f i) := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨o, Finset.mem_univ _, ?_⟩
    · by_cases hi : w i = 0
      · simp [hi]
      · have := hfg i hi
        exact mul_nonneg (mul_nonneg (hw i) ((hf i).trans this)) (sub_nonneg.2 this)
    · rw [hfo, sub_zero]
      exact mul_pos (mul_pos (lt_of_le_of_ne (hw o) ho.symm) hgo) hgo
  have e4 : ∑ i, w i * g i * (g i - f i) ≤ 0 := by
    have : ∀ i, w i * g i * (g i - f i) = w i * g i * g i - w i * f i * g i := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, e2]
    linarith
  linarith

/-- The core for `∑ w v vᵀ = I` in `ℝ³`. -/
theorem negative_triple_three {ι : Type} [Fintype ι] (v : ι → E) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h0 : ∀ i, w i ≠ 0 → v i ≠ 0)
    (horth : ∀ i j, w i ≠ 0 → w j ≠ 0 → i ≠ j → ⟪v i, v j⟫_ℝ ≠ 0)
    (H : ∀ y z : E, ∑ i, w i * ⟪v i, y⟫_ℝ * ⟪v i, z⟫_ℝ = ⟪y, z⟫_ℝ) :
    ∃ i j k, w i ≠ 0 ∧ w j ≠ 0 ∧ w k ≠ 0 ∧
      ⟪v i, v j⟫_ℝ * ⟪v i, v k⟫_ℝ * ⟪v j, v k⟫_ℝ < 0 := by
  refine negative_triple_core v w hw h0 horth (fun y => le_of_eq ?_) fun u => ?_
  · rw [← H y y]; exact Finset.sum_congr rfl fun i _ => by ring
  · obtain ⟨y, h1, h2⟩ := exists_orth u
    exact ⟨y, h1, h2, H y⟩

/-- A quadratic `A t² + 2 B t + C` with `A C < 0` has a root. -/
theorem quad_root {A B C : ℝ} (h : A * C < 0) : ∃ t, A * t ^ 2 + 2 * B * t + C = 0 := by
  have hA : A ≠ 0 := by rintro rfl; simp at h
  have hD : 0 ≤ B ^ 2 - A * C := by nlinarith [sq_nonneg B]
  refine ⟨(-B + √(B ^ 2 - A * C)) / A, ?_⟩
  have := Real.sq_sqrt hD
  field_simp
  linear_combination this

theorem sq3 {a b c : ℝ} (h : ¬0 < a ^ 2 + b ^ 2 + c ^ 2) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith),
    pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith),
    pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)⟩

/-- **A base on a negative triple.** -/
theorem base_core (p q r : E) (h : ⟪p, q⟫_ℝ * ⟪p, r⟫_ℝ * ⟪q, r⟫_ℝ < 0) :
    ∃ b : Fin 3 → E, IsBase b ∧ ⟪b 0, p⟫_ℝ = 0 ∧ ⟪b 1, q⟫_ℝ = 0 ∧ ⟪b 2, r⟫_ℝ = 0 := by
  have hpq : ⟪p, q⟫_ℝ ≠ 0 := by intro e; simp [e] at h
  simp only [inner3] at h hpq
  obtain ⟨p0, hp0⟩ : ∃ t, t = p 0 := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ t, t = p 1 := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ t, t = p 2 := ⟨_, rfl⟩
  obtain ⟨q0, hq0⟩ : ∃ t, t = q 0 := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ t, t = q 1 := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ t, t = q 2 := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ : ∃ t, t = r 0 := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ t, t = r 1 := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ t, t = r 2 := ⟨_, rfl⟩
  simp only [← hp0, ← hp1, ← hp2, ← hq0, ← hq1, ← hq2, ← hr0, ← hr1, ← hr2] at h hpq
  -- `m = p × q`, `n = m × p`: an orthogonal pair in the plane orthogonal to `p`
  obtain ⟨m0, hm0⟩ : ∃ t, t = p1 * q2 - p2 * q1 := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ t, t = p2 * q0 - p0 * q2 := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ t, t = p0 * q1 - p1 * q0 := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ t, t = m1 * p2 - m2 * p1 := ⟨_, rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ t, t = m2 * p0 - m0 * p2 := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ t, t = m0 * p1 - m1 * p0 := ⟨_, rfl⟩
  let F : ℝ → ℝ → ℝ → ℝ := fun a b c =>
    (a * q0 + b * q1 + c * q2) * (a * r0 + b * r1 + c * r2) -
      (a ^ 2 + b ^ 2 + c ^ 2) * (q0 * r0 + q1 * r1 + q2 * r2)
  let M := m0 ^ 2 + m1 ^ 2 + m2 ^ 2
  let P := p0 ^ 2 + p1 ^ 2 + p2 ^ 2
  have hM : 0 < M := by
    by_contra hh
    obtain ⟨z0, z1, z2⟩ := sq3 hh
    -- `P (q⬝r) = (p⬝q)(p⬝r)`
    have e : P * (q0 * r0 + q1 * r1 + q2 * r2) =
        (p0 * q0 + p1 * q1 + p2 * q2) * (p0 * r0 + p1 * r1 + p2 * r2) := by
      simp only [P]
      rw [hm0] at z0; rw [hm1] at z1; rw [hm2] at z2
      linear_combination (p1 * r2 - p2 * r1) * z0 + (p2 * r0 - p0 * r2) * z1 +
        (p0 * r1 - p1 * r0) * z2
    rw [← e] at h
    have hP : 0 ≤ P := by simp only [P]; positivity
    nlinarith [mul_nonneg hP (sq_nonneg (q0 * r0 + q1 * r1 + q2 * r2))]
  have hFm : F m0 m1 m2 = -(M * (q0 * r0 + q1 * r1 + q2 * r2)) := by
    simp only [F, M]; rw [hm0, hm1, hm2]; ring
  have hFn : F n0 n1 n2 =
      -(M * ((p0 * q0 + p1 * q1 + p2 * q2) * (p0 * r0 + p1 * r1 + p2 * r2))) := by
    simp only [F, M]; rw [hn0, hn1, hn2, hm0, hm1, hm2]; ring
  obtain ⟨t, ht⟩ := quad_root (A := F n0 n1 n2) (C := F m0 m1 m2)
    (B := ((m0 * q0 + m1 * q1 + m2 * q2) * (n0 * r0 + n1 * r1 + n2 * r2) +
      (n0 * q0 + n1 * q1 + n2 * q2) * (m0 * r0 + m1 * r1 + m2 * r2)) / 2 -
      (m0 * n0 + m1 * n1 + m2 * n2) * (q0 * r0 + q1 * r1 + q2 * r2)) (by
      rw [hFm, hFn]
      have := mul_neg_of_neg_of_pos h (mul_pos hM hM)
      linarith)
  obtain ⟨a0, ha0⟩ : ∃ s, s = m0 + t * n0 := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ s, s = m1 + t * n1 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ s, s = m2 + t * n2 := ⟨_, rfl⟩
  have hF : F a0 a1 a2 = 0 := by
    rw [← ht]; simp only [F]; rw [ha0, ha1, ha2]; ring
  have hap : a0 * p0 + a1 * p1 + a2 * p2 = 0 := by
    rw [ha0, ha1, ha2, hn0, hn1, hn2, hm0, hm1, hm2]; ring
  -- `a ≠ 0`: its product with `m` is `M`
  have ham : a0 * m0 + a1 * m1 + a2 * m2 = M := by
    simp only [M]; rw [ha0, ha1, ha2, hn0, hn1, hn2]; ring
  have hA : 0 < a0 ^ 2 + a1 ^ 2 + a2 ^ 2 := by
    by_contra hh
    have := sq3 hh
    rw [this.1, this.2.1, this.2.2] at ham
    linarith
  -- `b = a × q`
  obtain ⟨b0, hb0⟩ : ∃ s, s = a1 * q2 - a2 * q1 := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ s, s = a2 * q0 - a0 * q2 := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ s, s = a0 * q1 - a1 * q0 := ⟨_, rfl⟩
  have hB : 0 < b0 ^ 2 + b1 ^ 2 + b2 ^ 2 := by
    by_contra hh
    obtain ⟨z0, z1, z2⟩ := sq3 hh
    rw [hb0] at z0; rw [hb1] at z1; rw [hb2] at z2
    -- `|a|² (p⬝q) = (a⬝q)(a⬝p) = 0`
    have e : (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (p0 * q0 + p1 * q1 + p2 * q2) = 0 := by
      linear_combination (a0 * q0 + a1 * q1 + a2 * q2) * hap + (a1 * p2 - a2 * p1) * z0 +
        (a2 * p0 - a0 * p2) * z1 + (a0 * p1 - a1 * p0) * z2
    rcases mul_eq_zero.1 e with e | e
    · exact hA.ne' e
    · exact hpq e
  have hab : a0 * b0 + a1 * b1 + a2 * b2 = 0 := by rw [hb0, hb1, hb2]; ring
  -- `c = a × b`
  have hC : 0 < (a1 * b2 - a2 * b1) ^ 2 + (a2 * b0 - a0 * b2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 := by
    have : (a1 * b2 - a2 * b1) ^ 2 + (a2 * b0 - a0 * b2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 =
        (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
      linear_combination (-(a0 * b0 + a1 * b1 + a2 * b2)) * hab
    rw [this]; exact mul_pos hA hB
  have key : ∀ u0 u1 u2 : ℝ, 0 < u0 ^ 2 + u1 ^ 2 + u2 ^ 2 → (!₂[u0, u1, u2] : E) ≠ 0 := by
    intro u0 u1 u2 hu e
    have e0 : u0 = 0 := by simpa using congrArg (fun z : E => z 0) e
    have e1 : u1 = 0 := by simpa using congrArg (fun z : E => z 1) e
    have e2 : u2 = 0 := by simpa using congrArg (fun z : E => z 2) e
    rw [e0, e1, e2] at hu; simp at hu
  have h01 : ⟪(!₂[a0, a1, a2] : E), !₂[b0, b1, b2]⟫_ℝ = 0 := by
    rw [inner3]; simpa using hab
  have h02 : ⟪(!₂[a0, a1, a2] : E), !₂[a1 * b2 - a2 * b1, a2 * b0 - a0 * b2, a0 * b1 - a1 * b0]⟫_ℝ
      = 0 := by
    rw [inner3]; simp; ring
  have h12 : ⟪(!₂[b0, b1, b2] : E), !₂[a1 * b2 - a2 * b1, a2 * b0 - a0 * b2, a0 * b1 - a1 * b0]⟫_ℝ
      = 0 := by
    rw [inner3]; simp; ring
  refine ⟨![!₂[a0, a1, a2], !₂[b0, b1, b2],
    !₂[a1 * b2 - a2 * b1, a2 * b0 - a0 * b2, a0 * b1 - a1 * b0]], ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · exact key _ _ _ hA
    · exact key _ _ _ hB
    · exact key _ _ _ hC
  · intro k l hkl
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | skip
    · exact h01
    · exact h02
    · exact (real_inner_comm _ _).trans h01
    · exact h12
    · exact (real_inner_comm _ _).trans h02
    · exact (real_inner_comm _ _).trans h12
  · rw [inner3, ← hp0, ← hp1, ← hp2]; simpa using hap
  · rw [inner3, ← hq0, ← hq1, ← hq2]
    have : b0 * q0 + b1 * q1 + b2 * q2 = 0 := by rw [hb0, hb1, hb2]; ring
    simpa using this
  · rw [inner3, ← hr0, ← hr1, ← hr2]
    have : (a1 * b2 - a2 * b1) * r0 + (a2 * b0 - a0 * b2) * r1 + (a0 * b1 - a1 * b0) * r2 = 0 := by
      simp only [F] at hF
      rw [hb0, hb1, hb2]; linear_combination hF
    simpa using this

/-- The squared cosines of any vector with a base add up to 1 (without divisions by lengths). -/
theorem IsBase.parseval {b : Fin 3 → E} (hb : IsBase b) (y : E) :
    ∑ k, ⟪b k, y⟫_ℝ ^ 2 / ⟪b k, b k⟫_ℝ = ⟪y, y⟫_ℝ := by
  have hn : ∀ k, ‖b k‖ ≠ 0 := fun k => norm_ne_zero_iff.2 (hb.ne_zero k)
  have ho : Orthonormal ℝ fun k => ‖b k‖⁻¹ • b k := by
    refine ⟨fun k => ?_, fun k l hkl => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn k)]
    · simp only [real_inner_smul_left, real_inner_smul_right, hb.orth k l hkl, mul_zero]
  let B := basisOfOrthonormalOfCardEqFinrank ho (by simp)
  let O := B.toOrthonormalBasis (by simpa [B] using ho)
  have h := O.sum_sq_norm_inner_right y
  rw [real_inner_self_eq_norm_sq, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : O k = ‖b k‖⁻¹ • b k := by simp [O, B]
  rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow,
    inv_pow, div_eq_inv_mul]

/-- From a finite family of nonzero vectors whose part `x` has no two parallel ones: a subfamily
that contains `x`, without parallel vectors, such that every vector is a multiple of one in it. -/
theorem representatives {F : Type*} [AddCommGroup F] [Module ℝ F] {V K : Type} [Fintype V]
    [Fintype K] (x : V → F) (hx0 : ∀ v, x v ≠ 0) (hxp : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    (u : K → F) (hu : ∀ k, u k ≠ 0) :
    ∃ T : Finset (V ⊕ K), (∀ v, Sum.inl v ∈ T) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ r : ℝ, Sum.elim x u b ≠ r • Sum.elim x u a) ∧
      ∀ a, ∃ b ∈ T, ∃ r : ℝ, r ≠ 0 ∧ Sum.elim x u b = r • Sum.elim x u a := by
  classical
  have hz : ∀ a, Sum.elim x u a ≠ 0 := by rintro (v | k); exacts [hx0 v, hu k]
  let good : Finset (V ⊕ K) → Prop := fun T => (∀ v, Sum.inl v ∈ T) ∧
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ r : ℝ, Sum.elim x u b ≠ r • Sum.elim x u a
  have h0 : good (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    refine ⟨fun v => by simp, ?_⟩
    intro a ha b hb hab r
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at ha hb
    obtain ⟨v, rfl⟩ := ha
    obtain ⟨w, rfl⟩ := hb
    exact hxp v w (fun e => hab (by rw [e])) r
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image (Finset.univ.filter good) Finset.card
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  have hT' := (Finset.mem_filter.1 hT).2
  refine ⟨T, hT'.1, hT'.2, fun a => ?_⟩
  by_contra hno
  push Not at hno
  have haT : a ∉ T := fun h => hno a h 1 one_ne_zero (one_smul _ _).symm
  have hg : good (insert a T) := by
    refine ⟨fun v => Finset.mem_insert_of_mem (hT'.1 v), ?_⟩
    intro b hb d hd hbd r e
    have hr : r ≠ 0 := by rintro rfl; rw [zero_smul] at e; exact hz d e
    rcases Finset.mem_insert.1 hb with rfl | hb' <;> rcases Finset.mem_insert.1 hd with rfl | hd'
    · exact hbd rfl
    · exact hno d hd' r hr e
    · exact hno b hb' r⁻¹ (inv_ne_zero hr) (by rw [e, smul_smul, inv_mul_cancel₀ hr, one_smul])
    · exact hT'.2 b hb' d hd' hbd r e
  have := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)
  rw [Finset.card_insert_of_notMem haT] at this
  omega

end Balance
